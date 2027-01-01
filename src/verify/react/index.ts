// P11 Deep Idiomatic React component and whole-tree verifier entrypoints.
import { lineOf, loadTypeScript, parseSourceFile, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { VcCache } from "../cache"
import type { ProofLevel, TrustBoundaryItem } from "../../receipt"
import {
  checkAsyncAndStrictMode,
  checkBatchedLostUpdates,
  checkDependencySoundness,
  checkEffectTermination,
  checkHookInvariance,
  checkRefsAndSyncStore,
  type LoweredGuardSmt,
} from "./checks"
import { lowerReactModule } from "./lower"
import type { LoweredReactComponent, ReactFinding, ReactTreeOptions, ReactTreeReport, ReactVerificationReport, ReactVerifyOptions } from "./types"

export type {
  EffectTerminationLattice,
  HookSummary,
  ReactEffectKind,
  ReactFinding,
  ReactFindingCode,
  ReactTreeComponentSource,
  ReactTreeOptions,
  ReactTreeReport,
  ReactVerificationReport,
  ReactVerifyOptions,
} from "./types"

const DEFAULT_REACT_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Third-party hook internals",
    reason: "Opaque hooks are modeled only through caller-supplied hookSummaries (fail-closed when omitted).",
    mitigation: "Provide declarative hookSummaries or test runtime behavior with the browser oracle.",
  },
  {
    surface: "Dynamic runtime children and lazy bundles",
    reason: "Dynamic children props and React.lazy boundaries cannot be resolved purely statically.",
    mitigation: "Verify composed routes under @ontoapp/screenproof/browser.",
  },
]

const IMPLICIT_SUB_TAILS = new Set(["subscribe", "addListener", "listen"])
const TIMER_CLEAR_BY_ACQUIRE: Readonly<Record<string, string>> = { setTimeout: "clearTimeout", setInterval: "clearInterval", requestAnimationFrame: "cancelAnimationFrame" }
const POOL_GEN_NAMES = new Set(["slots", "range", "times", "Array.from", "Array"])

interface GuardLowerCtx {
  readonly ts: TsModule
  readonly stateVar: string
  readonly decls: string[]
  sawState: boolean
  nextBool: number
}
const freshBool = (ctx: GuardLowerCtx): string => {
  const name = `b${ctx.nextBool}`
  ctx.nextBool += 1
  ctx.decls.push(`(declare-const ${name} Bool)`)
  return name
}
const lowerCmpOp = (ts: TsModule, k: import("typescript").SyntaxKind): string | undefined => {
  if (k === ts.SyntaxKind.GreaterThanToken) return ">"
  if (k === ts.SyntaxKind.GreaterThanEqualsToken) return ">="
  if (k === ts.SyntaxKind.LessThanToken) return "<"
  if (k === ts.SyntaxKind.LessThanEqualsToken) return "<="
  if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return "="
  return k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken ? "!=" : undefined
}
const lowerIntAtom = (ctx: GuardLowerCtx, raw: TsExpression): string | undefined => {
  const e = unwrapExpr(ctx.ts, raw)
  if (ctx.ts.isIdentifier(e) && e.text === ctx.stateVar) return ((ctx.sawState = true), "n")
  if (ctx.ts.isNumericLiteral(e)) return Number.isFinite(Number(e.text)) ? String(Math.trunc(Number(e.text))) : undefined
  const inner = ctx.ts.isPrefixUnaryExpression(e) && e.operator === ctx.ts.SyntaxKind.MinusToken ? lowerIntAtom(ctx, e.operand) : undefined
  return inner !== undefined ? `(- ${inner})` : undefined
}
const lowerGuardBool = (ctx: GuardLowerCtx, raw: TsExpression): string => {
  const { ts } = ctx
  const e = unwrapExpr(ts, raw)
  if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return e.kind === ts.SyntaxKind.TrueKeyword ? "true" : "false"
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return `(not ${lowerGuardBool(ctx, e.operand)})`
  if (ts.isBinaryExpression(e)) {
    const k = e.operatorToken.kind
    if (k === ts.SyntaxKind.AmpersandAmpersandToken) return `(and ${lowerGuardBool(ctx, e.left)} ${lowerGuardBool(ctx, e.right)})`
    if (k === ts.SyntaxKind.BarBarToken) return `(or ${lowerGuardBool(ctx, e.left)} ${lowerGuardBool(ctx, e.right)})`
    const op = lowerCmpOp(ts, k)
    const [l, r] = op !== undefined ? [lowerIntAtom(ctx, e.left), lowerIntAtom(ctx, e.right)] : [undefined, undefined]
    if (op !== undefined && l !== undefined && r !== undefined) return op === "!=" ? `(not (= ${l} ${r}))` : `(${op} ${l} ${r})`
  }
  return freshBool(ctx)
}
const isPosBound = (ts: TsModule, leftState: boolean, op: import("typescript").SyntaxKind, val: number, negated: boolean): boolean => {
  const [gt, gte, lt, lte] = [ts.SyntaxKind.GreaterThanToken, ts.SyntaxKind.GreaterThanEqualsToken, ts.SyntaxKind.LessThanToken, ts.SyntaxKind.LessThanEqualsToken]
  if (!negated) return leftState ? (op === gt && val >= 0) || (op === gte && val >= 1) : (op === lt && val <= 0) || (op === lte && val <= -1)
  return leftState ? (op === lte && val >= 0) || (op === lt && val >= 1) : (op === gte && val <= 0) || (op === gt && val <= -1)
}
const astEntailsPositive = (ts: TsModule, raw: TsExpression, stateVar: string, negated = false): boolean => {
  const e = unwrapExpr(ts, raw)
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return astEntailsPositive(ts, e.operand, stateVar, !negated)
  if (!ts.isBinaryExpression(e)) return false
  const k = e.operatorToken.kind
  if ((!negated && k === ts.SyntaxKind.AmpersandAmpersandToken) || (negated && k === ts.SyntaxKind.BarBarToken))
    return astEntailsPositive(ts, e.left, stateVar, negated) || astEntailsPositive(ts, e.right, stateVar, negated)
  if ((!negated && k === ts.SyntaxKind.BarBarToken) || (negated && k === ts.SyntaxKind.AmpersandAmpersandToken))
    return astEntailsPositive(ts, e.left, stateVar, negated) && astEntailsPositive(ts, e.right, stateVar, negated)
  const [lu, ru] = [unwrapExpr(ts, e.left), unwrapExpr(ts, e.right)]
  if (ts.isIdentifier(lu) && lu.text === stateVar && ts.isNumericLiteral(ru)) return isPosBound(ts, true, k, Number(ru.text), negated)
  return ts.isIdentifier(ru) && ru.text === stateVar && ts.isNumericLiteral(lu) && isPosBound(ts, false, k, Number(lu.text), negated)
}
const lowerGuardToSmt = (ts: TsModule, guardCond: string, stateVar: string): LoweredGuardSmt | undefined => {
  const sf = parseSourceFile(ts, "guard.ts", `const __g = (${guardCond})`)
  const stmt = sf.statements[0]
  if (stmt === undefined || !ts.isVariableStatement(stmt)) return undefined
  const init = stmt.declarationList.declarations[0]?.initializer
  if (init === undefined) return undefined
  const ctx: GuardLowerCtx = { ts, stateVar, decls: [], sawState: false, nextBool: 0 }
  const smt = lowerGuardBool(ctx, init)
  if (!ctx.sawState) return undefined
  return { decls: ctx.decls.length > 0 ? `${ctx.decls.join("\n")}\n` : "", smt, entailsPositive: astEntailsPositive(ts, init, stateVar) }
}

const tailOf = (ts: TsModule, expr: TsExpression): string => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) return u.name.text
  return ""
}
const isAbortedCheck = (ts: TsModule, expr: TsExpression, negated = false): boolean => {
  const e = unwrapExpr(ts, expr)
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return isAbortedCheck(ts, e.operand, !negated)
  return !negated && ts.isPropertyAccessExpression(e) && e.name.text === "aborted" && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "signal"
}
const refCurrentIdent = (ts: TsModule, n: TsNode): string | undefined =>
  ts.isPropertyAccessExpression(n) && n.name.text === "current" && ts.isIdentifier(n.expression) ? n.expression.text : undefined
const collectAstExemptions = (ts: TsModule, sf: TsSourceFile) => {
  const [implicitSubLeakLines, siblingClearedTimerLines, abortCloseRaceLines, staticIndexKeyLines, constArrays] = [
    new Set<number>(),
    new Set<number>(),
    new Set<number>(),
    new Set<number>(),
    new Set<string>(),
  ]
  const unmountClearedRefs = new Map<string, Set<string>>()
  const assignedRefTimers: { line: number; refName: string; acquire: string }[] = []
  const markCalls = (root: TsNode): void => {
    const v = (n: TsNode): void => {
      if (ts.isCallExpression(n)) abortCloseRaceLines.add(lineOf(sf, n))
      ts.forEachChild(n, v)
    }
    v(root)
  }
  const hasAbortOrCloseCleanup = (root: TsNode): boolean => {
    let ok = false
    const v = (n: TsNode): void => {
      if (ok) return
      const u = ts.isReturnStatement(n) && n.expression !== undefined ? unwrapExpr(ts, n.expression) : undefined
      if (u !== undefined && ts.isPropertyAccessExpression(u) && (u.name.text === "close" || u.name.text === "abort")) ok = true
      else if (ts.isCallExpression(n) && (tailOf(ts, n.expression) === "close" || tailOf(ts, n.expression) === "abort")) ok = true
      else ts.forEachChild(n, v)
    }
    v(root)
    return ok
  }
  const isStaticOrPool = (recv: TsExpression): boolean => {
    const u = unwrapExpr(ts, recv)
    if (ts.isArrayLiteralExpression(u) || (ts.isIdentifier(u) && constArrays.has(u.text))) return true
    if (!ts.isCallExpression(u)) return false
    const name = ts.isIdentifier(u.expression) ? u.expression.text : u.expression.getText(sf)
    return (
      POOL_GEN_NAMES.has(name) ||
      (ts.isPropertyAccessExpression(u.expression) &&
        u.expression.name.text === "fill" &&
        ts.isCallExpression(u.expression.expression) &&
        u.expression.expression.expression.getText(sf) === "Array")
    )
  }
  const enterBlocks = (node: TsNode): void => {
    if (ts.isBlock(node)) markGuarded(node)
    else ts.forEachChild(node, enterBlocks)
  }
  const markGuarded = (block: import("typescript").Block): void => {
    let aborted = false
    for (const st of block.statements) {
      if (aborted) markCalls(st)
      if (ts.isIfStatement(st) && isAbortedCheck(ts, st.expression) && ts.isReturnStatement(st.thenStatement)) aborted = true
      else if (
        ts.isIfStatement(st) &&
        ts.isPrefixUnaryExpression(st.expression) &&
        st.expression.operator === ts.SyntaxKind.ExclamationToken &&
        isAbortedCheck(ts, st.expression.operand)
      )
        markCalls(st.thenStatement)
      else enterBlocks(st)
    }
  }
  const scanEffect = (body: import("typescript").Block, isUnmountOnly: boolean): void => {
    if (hasAbortOrCloseCleanup(body)) markGuarded(body)
    const scan = (k: TsNode): void => {
      if (ts.isBinaryExpression(k) && k.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        const refName = refCurrentIdent(ts, k.left)
        const rhs = unwrapExpr(ts, k.right)
        if (refName !== undefined && ts.isCallExpression(rhs) && TIMER_CLEAR_BY_ACQUIRE[tailOf(ts, rhs.expression)] !== undefined)
          assignedRefTimers.push({ line: lineOf(sf, rhs), refName, acquire: tailOf(ts, rhs.expression) })
      }
      if (isUnmountOnly && ts.isCallExpression(k) && k.arguments[0] !== undefined) {
        const refName = refCurrentIdent(ts, unwrapExpr(ts, k.arguments[0]))
        if (refName !== undefined) (unmountClearedRefs.get(refName) ?? unmountClearedRefs.set(refName, new Set()).get(refName)!).add(tailOf(ts, k.expression))
      }
      ts.forEachChild(k, scan)
    }
    scan(body)
  }
  const scanArrays = (n: TsNode): void => {
    if (ts.isVariableStatement(n) && (n.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      for (const d of n.declarationList.declarations)
        if (ts.isIdentifier(d.name) && d.initializer !== undefined && ts.isArrayLiteralExpression(unwrapExpr(ts, d.initializer))) constArrays.add(d.name.text)
    }
    ts.forEachChild(n, scanArrays)
  }
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const hook = tailOf(ts, n.expression)
      const cb = hook === "useEffect" || hook === "useLayoutEffect" ? n.arguments[0] : undefined
      if (cb !== undefined && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) {
        const isUnmount = n.arguments[1] !== undefined && ts.isArrayLiteralExpression(n.arguments[1]) && n.arguments[1].elements.length === 0
        if (!ts.isBlock(cb.body)) {
          const bc = unwrapExpr(ts, cb.body)
          if (ts.isCallExpression(bc) && IMPLICIT_SUB_TAILS.has(tailOf(ts, bc.expression))) implicitSubLeakLines.add(lineOf(sf, bc))
        } else scanEffect(cb.body, isUnmount)
      }
      if (ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "map" && isStaticOrPool(n.expression.expression) && n.arguments[0] !== undefined) {
        const markKeys = (k: TsNode): void => {
          if (ts.isJsxOpeningElement(k) || ts.isJsxSelfClosingElement(k)) staticIndexKeyLines.add(lineOf(sf, k))
          ts.forEachChild(k, markKeys)
        }
        markKeys(n.arguments[0])
      }
    }
    ts.forEachChild(n, visit)
  }
  scanArrays(sf)
  visit(sf)
  for (const t of assignedRefTimers) {
    const clearer = TIMER_CLEAR_BY_ACQUIRE[t.acquire]
    if (clearer !== undefined && unmountClearedRefs.get(t.refName)?.has(clearer) === true) siblingClearedTimerLines.add(t.line)
  }
  return { implicitSubLeakLines, siblingClearedTimerLines, abortCloseRaceLines, staticIndexKeyLines }
}

const checkReactSmtOpts = (opts: ReactVerifyOptions & { readonly cache?: VcCache }) => ({
  ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.skipSmt !== undefined ? { skipSmt: opts.skipSmt } : {}),
})
const verifyLoweredComponent = async (
  comp: LoweredReactComponent,
  opts: ReactVerifyOptions & { readonly cache?: VcCache },
  ts: TsModule | undefined,
  exemptions: ReturnType<typeof collectAstExemptions> | undefined
): Promise<ReactVerificationReport> => {
  const smtOpts = checkReactSmtOpts(opts)
  const batchRes = await checkBatchedLostUpdates(comp, smtOpts)
  const termRes = await checkEffectTermination(comp, {
    ...smtOpts,
    ...(opts.maxBmcDepth !== undefined ? { maxBmcDepth: opts.maxBmcDepth } : {}),
    ...(ts !== undefined ? { resolveGuardSmt: (cond, stateVar) => lowerGuardToSmt(ts, cond, stateVar) } : {}),
  })
  const asyncStrict = checkAsyncAndStrictMode(comp).filter((f) => {
    if (f.code === "strictmode-resource-leak" && (exemptions?.implicitSubLeakLines.has(f.line) || exemptions?.siblingClearedTimerLines.has(f.line))) return false
    return !(f.code === "async-unmount-race" && exemptions?.abortCloseRaceLines.has(f.line))
  })
  const keyFindings: ReactFinding[] = comp.jsxElements.flatMap((el) => {
    if (!el.insideMap || (el.hasKey && !el.keyIsIndex) || (el.hasKey && el.keyIsIndex && exemptions?.staticIndexKeyLines.has(el.line))) return []
    const message = el.hasKey
      ? `List item <${el.tag}> uses array index as React key, which corrupts state on reorder.`
      : `List item <${el.tag}> inside .map() is missing a stable React key prop.`
    return [
      {
        code: "unstable-list-key" as const,
        severity: el.hasKey ? ("warning" as const) : ("error" as const),
        component: comp.name,
        line: el.line,
        level: "static-ir-proved" as const,
        message,
      },
    ]
  })
  const findings = [
    ...checkHookInvariance(comp),
    ...batchRes.findings,
    ...checkDependencySoundness(comp),
    ...asyncStrict,
    ...termRes.findings,
    ...checkRefsAndSyncStore(comp),
    ...keyFindings,
  ]
  const receipts = [...batchRes.receipts, ...termRes.receipts]
  const proofLevel: ProofLevel = receipts.length > 0 ? "smt-proved" : termRes.lattice.level === "bounded-model-checked" ? "bounded-model-checked" : "static-ir-proved"
  return {
    ok: !findings.some((f) => f.severity === "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    component: comp.name,
    proofLevel,
    effectsUsed: [...comp.effectsUsed],
    termination: termRes.lattice,
    findings,
    receipts,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}

/**
 * Verify a single React `.tsx` component against the P11 closed abstract effect algebra.
 * Lowers hooks, async CPS points, refs, sync stores, and effect termination obligations.
 */
const SOLID_IMPORT_RE = /\bfrom\s+["']solid-js(?:\/[^"']*)?["']|\bimport\s+["']solid-js(?:\/[^"']*)?["']/
const REACT_IMPORT_RE = /\bfrom\s+["'](?:react|react-dom|react-native|preact)(?:\/[^"']*)?["']/
const isNonReactJsxModule = (source: string): boolean => SOLID_IMPORT_RE.test(source) && !REACT_IMPORT_RE.test(source)

export const verifyReactComponent = async (
  source: string,
  opts: ReactVerifyOptions & { readonly cache?: VcCache; readonly sourceFile?: import("typescript").SourceFile } = {}
): Promise<ReactVerificationReport> => {
  if (isNonReactJsxModule(source)) {
    const component = opts.fileName ?? "component.tsx"
    return {
      ok: true,
      inconclusive: false,
      component,
      proofLevel: "static-ir-proved",
      effectsUsed: [],
      termination: { status: "proved", reason: "acyclic", level: "static-ir-proved" },
      findings: [],
      receipts: [],
      trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
    }
  }
  const ts = await loadTypeScript()
  const sf = ts !== undefined ? (opts.sourceFile ?? parseSourceFile(ts, opts.fileName ?? "component.tsx", source)) : undefined
  const exemptions = ts !== undefined && sf !== undefined ? collectAstExemptions(ts, sf) : undefined
  const lowered = await lowerReactModule(source, opts.fileName ?? "component.tsx", opts.hookSummaries ?? {}, sf)
  if (lowered.unsupported.length > 0 || lowered.components.length === 0) {
    const component = opts.fileName ?? "component.tsx"
    const message = lowered.unsupported[0] ?? "No React component found in source"
    return {
      ok: false,
      inconclusive: true,
      component,
      proofLevel: "static-ir-proved",
      effectsUsed: [],
      termination: { status: "inconclusive", reason: "unresolved-cycle", level: "bounded-model-checked", cycle: [] },
      findings: [{ code: "opaque-hook-unmodeled", severity: "inconclusive", component, line: 1, level: "static-ir-proved", message }],
      receipts: [],
      trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
    }
  }
  if (lowered.components.length === 1) return verifyLoweredComponent(lowered.components[0]!, opts, ts, exemptions)
  const reports: ReactVerificationReport[] = []
  for (const comp of lowered.components) reports.push(await verifyLoweredComponent(comp, opts, ts, exemptions))
  const findings = reports.flatMap((r) => r.findings)
  const receipts = reports.flatMap((r) => r.receipts)
  const effectsUsed = [...new Set(reports.flatMap((r) => r.effectsUsed))]
  const termination = reports.find((r) => r.termination.status === "fail")?.termination ??
    reports.find((r) => r.termination.status === "inconclusive")?.termination ??
    reports[0]?.termination ?? { status: "proved" as const, reason: "acyclic" as const, level: "static-ir-proved" as const }
  const proofLevel: ProofLevel = receipts.length > 0 ? "smt-proved" : reports.some((r) => r.proofLevel === "bounded-model-checked") ? "bounded-model-checked" : "static-ir-proved"
  return {
    ok: !findings.some((f) => f.severity === "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    component: reports.map((r) => r.component).join(", "),
    proofLevel,
    effectsUsed,
    termination,
    findings,
    receipts,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}

/**
 * Verify a composed tree of React components for Provider dominance, parent `key` composition,
 * dynamic `children`/`React.lazy` boundary accuracy (`oracle-checked`), and per-component P11 proofs.
 */
export const verifyReactTree = async (opts: ReactTreeOptions & { readonly cache?: VcCache }): Promise<ReactTreeReport> => {
  const byName = new Map<string, LoweredReactComponent>()
  const reports: ReactVerificationReport[] = []
  const treeFindings: ReactFinding[] = []
  let hasDynamicBoundary = false

  const ts = await loadTypeScript()
  for (const entry of opts.components) {
    const entryFile = entry.fileName ?? `${entry.name}.tsx`
    const sf = ts !== undefined ? parseSourceFile(ts, entryFile, entry.source) : undefined
    const exemptions = ts !== undefined && sf !== undefined ? collectAstExemptions(ts, sf) : undefined
    const lowered = await lowerReactModule(entry.source, entryFile, opts.hookSummaries ?? {}, sf)
    for (const comp of lowered.components) {
      byName.set(comp.name, comp)
      reports.push(
        await verifyLoweredComponent(
          comp,
          {
            ...(entry.fileName !== undefined ? { fileName: entry.fileName } : {}),
            ...(opts.hookSummaries !== undefined ? { hookSummaries: opts.hookSummaries } : {}),
            ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
            ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
            ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
            ...(opts.skipSmt !== undefined ? { skipSmt: opts.skipSmt } : {}),
          },
          ts,
          exemptions
        )
      )
    }
  }

  const root = byName.get(opts.rootComponent)
  if (root === undefined) {
    treeFindings.push({
      code: "dynamic-tree-boundary",
      severity: "inconclusive",
      component: opts.rootComponent,
      line: 1,
      level: "oracle-checked",
      message: `Root component "${opts.rootComponent}" not found in supplied tree components.`,
    })
    return {
      ok: true,
      inconclusive: true,
      rootComponent: opts.rootComponent,
      proofLevel: "oracle-checked",
      components: reports,
      findings: treeFindings,
      trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
    }
  }
  const walkDominance = (comp: LoweredReactComponent, activeProviders: ReadonlySet<string>, stack: ReadonlySet<string>): void => {
    if (stack.has(comp.name)) return
    const nextStack = new Set([...stack, comp.name])
    if (comp.hasDynamicChildren || comp.hasLazyChild) {
      hasDynamicBoundary = true
      const reason = comp.hasLazyChild ? "uses React.lazy" : "renders dynamic children"
      treeFindings.push({
        code: "dynamic-tree-boundary",
        severity: "inconclusive",
        component: comp.name,
        line: comp.line,
        level: "oracle-checked",
        message: `Component "${comp.name}" ${reason}; subtree dominance downgraded to oracle-checked.`,
      })
    }
    for (const ctx of comp.contextVars) {
      if (activeProviders.has(ctx.contextName)) continue
      treeFindings.push({
        code: "missing-context-provider",
        severity: "error",
        component: comp.name,
        line: ctx.line,
        level: "static-ir-proved",
        message: `Component "${comp.name}" calls useContext(${ctx.contextName}) without an enclosing <${ctx.contextName}.Provider> on this render path.`,
        counterexample: `${[...nextStack].join(" -> ")} lacks <${ctx.contextName}.Provider>`,
      })
    }
    const providersForNode = (idx: number): ReadonlySet<string> => {
      let provided: Set<string> | undefined
      for (let cur = idx; cur >= 0;) {
        const node = comp.jsxElements[cur]
        if (node === undefined) break
        if (node.isProvider && node.contextName !== undefined) (provided ??= new Set(activeProviders)).add(node.contextName)
        cur = node.parentIndex
      }
      return provided ?? activeProviders
    }
    for (const el of comp.jsxElements) {
      const childComp = byName.get(el.tag)
      if (childComp !== undefined) walkDominance(childComp, providersForNode(el.parentIndex), nextStack)
    }
  }
  walkDominance(root, new Set<string>(), new Set<string>())
  const allFindings = [...reports.flatMap((r) => r.findings), ...treeFindings]
  return {
    ok: !allFindings.some((f) => f.severity === "error"),
    inconclusive: allFindings.some((f) => f.severity === "inconclusive"),
    rootComponent: opts.rootComponent,
    proofLevel: hasDynamicBoundary ? "oracle-checked" : "static-ir-proved",
    components: reports,
    findings: allFindings,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}
