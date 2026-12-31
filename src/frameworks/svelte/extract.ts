// lemmascript-exempt(io-adapter): AST extractor for Svelte 5 runes obligations across .svelte scripts and .svelte.ts/.js modules.
import { checkSvelteDerivedCall, checkSvelteRawBlock, isReadIdent, type SvelteCheckUnit } from "./extract-checks"
import { extractSvelteScripts, isSvelteSfcPath, mapScriptLineToSfc } from "./sfc"

type TS = typeof import("typescript")
type N = import("typescript").Node
type Expr = import("typescript").Expression
type FnNode = import("typescript").ArrowFunction | import("typescript").FunctionExpression | import("typescript").FunctionDeclaration

export type SvelteRuleId =
  | "svelte/effect-state-cycle"
  | "svelte/derived-impure-write"
  | "svelte/effect-async-tracking-loss"
  | "svelte/state-raw-inplace-mutation"
  | "svelte/effect-missing-cleanup"

export interface SvelteObligation {
  readonly id: string
  readonly ruleId: SvelteRuleId
  readonly file: string
  readonly line: number
  readonly status: "safe" | "violation"
  readonly subject: string
  readonly message: string
  readonly counterexample?: string
  readonly detail: SvelteObligationDetail
}

export type SvelteObligationDetail =
  | { readonly kind: "effect-cycle"; readonly edge: "acyclic" | "direct" | "derived"; readonly hasGuard: boolean }
  | { readonly kind: "derived-purity"; readonly writesCount: number }
  | { readonly kind: "async-boundary"; readonly preAwaitReads: number; readonly postAwaitReads: number; readonly postAwaitCleanup: boolean }
  | { readonly kind: "raw-mutation"; readonly freshRef: boolean }
  | { readonly kind: "effect-cleanup"; readonly acquiresResource: boolean; readonly returnsCleanup: boolean; readonly cleanupAfterAwait: boolean }

interface RuneBindings {
  readonly stateVars: Set<string>
  readonly rawStateVars: Set<string>
  readonly derivedDeps: Map<string, Set<string>>
}
interface ExtractUnit {
  readonly file: string
  readonly sf: import("typescript").SourceFile
  readonly ts: TS
  readonly mapLine: (line: number) => number
  readonly bindings: RuneBindings
  readonly out: SvelteObligation[]
}
interface EffectWrite {
  readonly name: string
  readonly line: number
  readonly guarded: boolean
}
interface AsyncScanResult {
  awaitLine: number | undefined
  preAwaitReads: number
  postAwaitReads: Array<{ readonly name: string; readonly line: number }>
  postAwaitCleanupLine: number | undefined
}

const STATE_RUNES = new Set(["$state", "$state.raw", "$state.frozen"])
const DERIVED_RUNES = new Set(["$derived", "$derived.by"])
const EFFECT_RUNES = new Set(["$effect", "$effect.pre"])
const MUTATING_METHODS = new Set(["push", "pop", "splice", "sort", "reverse", "shift", "unshift", "set", "delete", "add", "clear"])
const RESOURCE_CALLS = new Set(["setInterval", "setTimeout", "requestAnimationFrame", "addEventListener", "subscribe"])
const RESOURCE_CTORS = new Set(["EventSource", "WebSocket", "ResizeObserver", "MutationObserver", "IntersectionObserver"])

const compareTokens = (ts: TS): ReadonlySet<import("typescript").SyntaxKind> =>
  new Set([
    ts.SyntaxKind.ExclamationEqualsEqualsToken,
    ts.SyntaxKind.ExclamationEqualsToken,
    ts.SyntaxKind.EqualsEqualsEqualsToken,
    ts.SyntaxKind.EqualsEqualsToken,
    ts.SyntaxKind.LessThanToken,
    ts.SyntaxKind.LessThanEqualsToken,
    ts.SyntaxKind.GreaterThanToken,
    ts.SyntaxKind.GreaterThanEqualsToken,
  ])

const isFn = (ts: TS, node: N): node is FnNode => ts.isArrowFunction(node) || ts.isFunctionExpression(node) || ts.isFunctionDeclaration(node)
const isAssignTok = (ts: TS, kind: import("typescript").SyntaxKind): boolean => kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment
const isIncDecTok = (ts: TS, kind: import("typescript").SyntaxKind): boolean => kind === ts.SyntaxKind.PlusPlusToken || kind === ts.SyntaxKind.MinusMinusToken
const isIncDec = (ts: TS, node: N): node is import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression =>
  (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) && isIncDecTok(ts, node.operator)
const isAssignExpr = (ts: TS, node: N): node is import("typescript").BinaryExpression => ts.isBinaryExpression(node) && isAssignTok(ts, node.operatorToken.kind)
const isMutatedBase = (ts: TS, expr: Expr): expr is import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression =>
  ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)
const isAsyncFn = (ts: TS, fn: import("typescript").FunctionLikeDeclarationBase): boolean =>
  ts.canHaveModifiers(fn) && ts.getModifiers(fn)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) === true
const unwrapParens = (ts: TS, expr: Expr): Expr => (ts.isParenthesizedExpression(expr) ? unwrapParens(ts, expr.expression) : expr)
const getLine = (unit: ExtractUnit, node: N): number => unit.mapLine(unit.sf.getLineAndCharacterOfPosition(node.getStart(unit.sf)).line + 1)
const hasMember = (names: ReadonlySet<string>, v: string | undefined): v is string => v !== undefined && names.has(v)
const isReactive = (b: RuneBindings, name: string): boolean => b.stateVars.has(name) || b.derivedDeps.has(name)
const pushOb = (unit: ExtractUnit, ob: Omit<SvelteObligation, "id">): void => {
  unit.out.push({ id: `${ob.ruleId.replace("svelte/", "")}_${unit.out.length + 1}`, ...ob })
}

const getCallName = (ts: TS, expr: Expr): string | undefined => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression)) return `${expr.expression.text}.${expr.name.text}`
  return undefined
}
const isUntrack = (ts: TS, node: N): boolean => ts.isCallExpression(node) && getCallName(ts, node.expression) === "untrack"
const rootIdent = (ts: TS, expr: Expr): string | undefined => {
  if (ts.isIdentifier(expr)) return expr.text
  const inner = isMutatedBase(ts, expr) ? expr.expression : undefined
  return inner !== undefined ? rootIdent(ts, inner) : undefined
}
const matchRoot = (ts: TS, expr: Expr, names: ReadonlySet<string>): string | undefined => {
  const root = rootIdent(ts, expr)
  return hasMember(names, root) ? root : undefined
}
const writeTarget = (ts: TS, node: N, names: ReadonlySet<string>): string | undefined => {
  if (isAssignExpr(ts, node)) return matchRoot(ts, node.left, names)
  return isIncDec(ts, node) ? matchRoot(ts, node.operand, names) : undefined
}
const isMutatingPropCall = (ts: TS, callee: Expr): callee is import("typescript").PropertyAccessExpression =>
  ts.isPropertyAccessExpression(callee) && MUTATING_METHODS.has(callee.name.text)
const mutCallTarget = (ts: TS, node: N, names: ReadonlySet<string>): string | undefined =>
  ts.isCallExpression(node) && isMutatingPropCall(ts, node.expression) ? matchRoot(ts, node.expression.expression, names) : undefined
const writeOrMutTarget = (ts: TS, node: N, names: ReadonlySet<string>): string | undefined => writeTarget(ts, node, names) ?? mutCallTarget(ts, node, names)
const isMutatedAssign = (ts: TS, node: N): node is import("typescript").BinaryExpression => isAssignExpr(ts, node) && isMutatedBase(ts, node.left)
const isMutatedIncDec = (ts: TS, node: N): node is import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression =>
  isIncDec(ts, node) && isMutatedBase(ts, node.operand)
const inPlaceTarget = (ts: TS, node: N, names: ReadonlySet<string>): string | undefined => {
  if (isMutatedAssign(ts, node)) return matchRoot(ts, node.left, names)
  if (isMutatedIncDec(ts, node)) return matchRoot(ts, node.operand, names)
  return mutCallTarget(ts, node, names)
}

const collectIdents = (ts: TS, root: N, out: Set<string>): void => {
  const visit = (node: N): void => {
    if (isUntrack(ts, node)) return
    if (isReadIdent(ts, node)) out.add(node.text)
    ts.forEachChild(node, visit)
  }
  visit(root)
}
const recordDerived = (ts: TS, name: string, init: import("typescript").CallExpression, bindings: RuneBindings): void => {
  const deps = new Set<string>()
  for (const arg of init.arguments) collectIdents(ts, arg, deps)
  bindings.derivedDeps.set(name, deps)
}
const markStateRune = (callName: string, name: string, bindings: RuneBindings): void => {
  if (STATE_RUNES.has(callName)) bindings.stateVars.add(name)
  if (callName === "$state.raw") bindings.rawStateVars.add(name)
}
const recordRuneCall = (ts: TS, name: string, init: import("typescript").CallExpression, bindings: RuneBindings): void => {
  const callName = getCallName(ts, init.expression) ?? ""
  markStateRune(callName, name, bindings)
  if (DERIVED_RUNES.has(callName)) recordDerived(ts, name, init, bindings)
}
const isRuneDecl = (
  ts: TS,
  node: N
): node is import("typescript").VariableDeclaration & { name: import("typescript").Identifier; initializer: import("typescript").CallExpression } =>
  ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined && ts.isCallExpression(node.initializer)
const collectRuneBindings = (ts: TS, sf: import("typescript").SourceFile): RuneBindings => {
  const bindings: RuneBindings = { stateVars: new Set(), rawStateVars: new Set(), derivedDeps: new Map() }
  const visit = (node: N): void => {
    if (isRuneDecl(ts, node)) recordRuneCall(ts, node.name.text, node.initializer, bindings)
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return bindings
}

const searchDerivedChildren = (target: string, cur: string, deps: ReadonlyMap<string, ReadonlySet<string>>, seen: Set<string>): readonly string[] | undefined => {
  for (const next of deps.get(cur) ?? []) {
    const rest = findDerivedPath(target, next, deps, seen)
    if (rest !== undefined) return [cur, ...rest]
  }
  return undefined
}
const findDerivedPath = (target: string, cur: string, deps: ReadonlyMap<string, ReadonlySet<string>>, seen: Set<string>): readonly string[] | undefined => {
  if (cur === target) return [cur]
  if (seen.has(cur)) return undefined
  seen.add(cur)
  return searchDerivedChildren(target, cur, deps, seen)
}
const resolveReadChain = (read: string, write: string, b: RuneBindings): readonly string[] | undefined => {
  if (read === write) return [read]
  return b.derivedDeps.has(read) ? findDerivedPath(write, read, b.derivedDeps, new Set()) : undefined
}
const hasIdent = (ts: TS, expr: N, target: string): boolean => {
  let found = false
  const visit = (node: N): void => {
    if (isReadIdent(ts, node) && node.text === target) found = true
    if (!found) ts.forEachChild(node, visit)
  }
  visit(expr)
  return found
}
const isCompareGuard = (ts: TS, cond: Expr, target: string): boolean => {
  if (!hasIdent(ts, cond, target)) return false
  if (ts.isPrefixUnaryExpression(cond)) return cond.operator === ts.SyntaxKind.ExclamationToken
  return ts.isBinaryExpression(cond) && compareTokens(ts).has(cond.operatorToken.kind)
}
const isWriteLhs = (ts: TS, node: N): boolean => isAssignExpr(ts, node.parent) && node.parent.left === node
const isNewReactiveRead = (unit: ExtractUnit, text: string, reads: ReadonlyMap<string, number>): boolean => isReactive(unit.bindings, text) && !reads.has(text)
const maybeRecordRead = (unit: ExtractUnit, node: N, reads: Map<string, number>): void => {
  if (!isReadIdent(unit.ts, node) || isWriteLhs(unit.ts, node)) return
  if (isNewReactiveRead(unit, node.text, reads)) reads.set(node.text, getLine(unit, node))
}
const collectEffectReads = (unit: ExtractUnit, body: N): Map<string, number> => {
  const reads = new Map<string, number>()
  const visit = (node: N): void => {
    if (isUntrack(unit.ts, node) || isFn(unit.ts, node)) return
    maybeRecordRead(unit, node, reads)
    unit.ts.forEachChild(node, visit)
  }
  visit(body)
  return reads
}
const visitEffectIf = (node: import("typescript").IfStatement, guards: readonly Expr[], visit: (n: N, g: readonly Expr[]) => void): void => {
  const next = [...guards, node.expression]
  visit(node.thenStatement, next)
  if (node.elseStatement !== undefined) visit(node.elseStatement, next)
}
const collectEffectWrites = (unit: ExtractUnit, body: N): EffectWrite[] => {
  const writes: EffectWrite[] = []
  const visit = (node: N, guards: readonly Expr[]): void => {
    if (isFn(unit.ts, node)) return
    const written = writeOrMutTarget(unit.ts, node, unit.bindings.stateVars)
    if (written !== undefined) writes.push({ name: written, line: getLine(unit, node), guarded: guards.some((g) => isCompareGuard(unit.ts, g, written)) })
    if (unit.ts.isIfStatement(node)) return visitEffectIf(node, guards, visit)
    unit.ts.forEachChild(node, (child) => visit(child, guards))
  }
  visit(body, [])
  return writes
}
const findCycle = (reads: ReadonlyMap<string, number>, writes: readonly EffectWrite[], b: RuneBindings) => {
  for (const w of writes) {
    for (const [readName] of reads) {
      const chain = resolveReadChain(readName, w.name, b)
      if (chain !== undefined) return { write: w, chain }
    }
  }
  return undefined
}
const pushCycleOb = (unit: ExtractUnit, write: EffectWrite, chain: readonly string[], effectLine: number): void => {
  const edge = chain.length > 1 ? "derived" : "direct"
  const pathText = [...chain, write.name].join(" -> ")
  if (write.guarded)
    return pushOb(unit, {
      ruleId: "svelte/effect-state-cycle",
      file: unit.file,
      line: write.line,
      status: "safe",
      subject: write.name,
      message: `$effect write to "${write.name}" is protected by a converging guard.`,
      detail: { kind: "effect-cycle", edge, hasGuard: true },
    })
  const dEdge = edge === "derived" ? "DerivedCycle" : "DirectCycle"
  pushOb(unit, {
    ruleId: "svelte/effect-state-cycle",
    file: unit.file,
    line: write.line,
    status: "violation",
    subject: write.name,
    message: `$effect reads and writes $state "${write.name}" without a converging guard (${pathText}), risking an infinite reactive flush loop.`,
    counterexample: `Effect@${effectLine} reads ${pathText} and writes "${write.name}" at line ${write.line} with no guard -> !IsAcyclicFlush(${dEdge}, false).`,
    detail: { kind: "effect-cycle", edge, hasGuard: false },
  })
}
const checkEffectCycle = (unit: ExtractUnit, body: N, effectLine: number): void => {
  const match = findCycle(collectEffectReads(unit, body), collectEffectWrites(unit, body), unit.bindings)
  if (match === undefined)
    return pushOb(unit, {
      ruleId: "svelte/effect-state-cycle",
      file: unit.file,
      line: effectLine,
      status: "safe",
      subject: `$effect@${effectLine}`,
      message: "$effect has no read/write state cycle.",
      detail: { kind: "effect-cycle", edge: "acyclic", hasGuard: false },
    })
  pushCycleOb(unit, match.write, match.chain, effectLine)
}

const pickRes = (name: string, prefix: string): string | undefined => (RESOURCE_CALLS.has(name) ? `${prefix}${name}` : undefined)
const resourceCallName = (ts: TS, expr: Expr): string | undefined => {
  if (ts.isIdentifier(expr)) return pickRes(expr.text, "")
  return ts.isPropertyAccessExpression(expr) ? pickRes(expr.name.text, ".") : undefined
}
const ctorResourceName = (ts: TS, node: import("typescript").NewExpression): string | undefined =>
  ts.isIdentifier(node.expression) && RESOURCE_CTORS.has(node.expression.text) ? `new ${node.expression.text}` : undefined
const resourceName = (ts: TS, node: N): string | undefined => {
  if (ts.isNewExpression(node)) return ctorResourceName(ts, node)
  return ts.isCallExpression(node) ? resourceCallName(ts, node.expression) : undefined
}
const findResource = (unit: ExtractUnit, body: N): { readonly name: string; readonly line: number } | undefined => {
  let found: { readonly name: string; readonly line: number } | undefined
  const visit = (node: N): void => {
    if (found !== undefined || isFn(unit.ts, node)) return
    const name = resourceName(unit.ts, node)
    if (name !== undefined) {
      found = { name, line: getLine(unit, node) }
      return
    }
    unit.ts.forEachChild(node, visit)
  }
  visit(body)
  return found
}
const isReturnWithExpr = (ts: TS, node: N): boolean => ts.isReturnStatement(node) && node.expression !== undefined
const hasReturnExpr = (ts: TS, body: N): boolean => {
  let found = false
  const visit = (node: N): void => {
    if (found || isFn(ts, node)) return
    if (isReturnWithExpr(ts, node)) found = true
    ts.forEachChild(node, visit)
  }
  visit(body)
  return found
}
const hasSyncCleanup = (ts: TS, fn: import("typescript").FunctionLikeDeclarationBase): boolean => fn.body !== undefined && !isAsyncFn(ts, fn) && hasReturnExpr(ts, fn.body)
const pushCleanupViolation = (unit: ExtractUnit, resource: { readonly name: string; readonly line: number }, effectLine: number, isAsync: boolean): void => {
  const reason = isAsync ? "inside an async $effect (returned Promise is ignored)" : "without returning a teardown function"
  pushOb(unit, {
    ruleId: "svelte/effect-missing-cleanup",
    file: unit.file,
    line: resource.line,
    status: "violation",
    subject: resource.name,
    message: `$effect acquires "${resource.name}" ${reason}, leaking listeners, timers, or subscriptions across re-runs and unmount.`,
    counterexample: `Effect@${effectLine} acquires "${resource.name}" at line ${resource.line} -> !CleanupContractSafe(true, ${isAsync}, ${isAsync}).`,
    detail: { kind: "effect-cleanup", acquiresResource: true, returnsCleanup: isAsync, cleanupAfterAwait: isAsync },
  })
}
const checkEffectCleanup = (unit: ExtractUnit, fn: import("typescript").FunctionLikeDeclarationBase, effectLine: number): void => {
  const resource = fn.body !== undefined ? findResource(unit, fn.body) : undefined
  if (resource === undefined) return
  if (hasSyncCleanup(unit.ts, fn))
    return pushOb(unit, {
      ruleId: "svelte/effect-missing-cleanup",
      file: unit.file,
      line: resource.line,
      status: "safe",
      subject: resource.name,
      message: `$effect acquires "${resource.name}" and returns a synchronous teardown.`,
      detail: { kind: "effect-cleanup", acquiresResource: true, returnsCleanup: true, cleanupAfterAwait: false },
    })
  pushCleanupViolation(unit, resource, effectLine, isAsyncFn(unit.ts, fn))
}

const recordAsyncRead = (unit: ExtractUnit, name: string, node: N, state: AsyncScanResult): void => {
  if (state.awaitLine === undefined) state.preAwaitReads += 1
  else state.postAwaitReads.push({ name, line: getLine(unit, node) })
}
const maybeRecordAsyncIdent = (unit: ExtractUnit, node: N, state: AsyncScanResult): void => {
  if (isReadIdent(unit.ts, node) && isReactive(unit.bindings, node.text)) recordAsyncRead(unit, node.text, node, state)
}
const scanAsyncExpr = (unit: ExtractUnit, node: N, state: AsyncScanResult): void => {
  if (isUntrack(unit.ts, node) || isFn(unit.ts, node)) return
  if (unit.ts.isAwaitExpression(node)) {
    scanAsyncExpr(unit, node.expression, state)
    state.awaitLine ??= getLine(unit, node)
    return
  }
  maybeRecordAsyncIdent(unit, node, state)
  unit.ts.forEachChild(node, (child) => scanAsyncExpr(unit, child, state))
}
const isPostAwaitReturn = (ts: TS, node: N, state: AsyncScanResult): boolean => ts.isReturnStatement(node) && node.expression !== undefined && state.awaitLine !== undefined
const scanAsyncBody = (unit: ExtractUnit, body: N): AsyncScanResult => {
  const state: AsyncScanResult = { awaitLine: undefined, preAwaitReads: 0, postAwaitReads: [], postAwaitCleanupLine: undefined }
  const visit = (node: N): void => {
    if (isFn(unit.ts, node)) return
    if (isPostAwaitReturn(unit.ts, node, state)) {
      state.postAwaitCleanupLine = getLine(unit, node)
      return
    }
    if (unit.ts.isBlock(node)) {
      node.statements.forEach(visit)
      return
    }
    scanAsyncExpr(unit, node, state)
  }
  visit(body)
  return state
}
const asAsyncIife = (ts: TS, node: N): FnNode | undefined => {
  if (!ts.isCallExpression(node)) return undefined
  const callee = unwrapParens(ts, node.expression)
  return isFn(ts, callee) && isAsyncFn(ts, callee) ? callee : undefined
}
const findAsyncIifes = (ts: TS, body: N): FnNode[] => {
  const out: FnNode[] = []
  const visit = (node: N): void => {
    const iife = asAsyncIife(ts, node)
    if (iife !== undefined) {
      out.push(iife)
      return
    }
    if (isFn(ts, node)) return
    ts.forEachChild(node, visit)
  }
  visit(body)
  return out
}
const asyncViolationMeta = (scan: AsyncScanResult, awaitLine: number): { readonly line: number; readonly kindMsg: string } => {
  const postRead = scan.postAwaitReads[0]
  return { line: postRead?.line ?? scan.postAwaitCleanupLine ?? awaitLine, kindMsg: postRead !== undefined ? `reads "${postRead.name}"` : "registers a cleanup return" }
}
const pushAsyncViolation = (unit: ExtractUnit, scan: AsyncScanResult, effectLine: number, awaitLine: number): void => {
  const postCleanup = scan.postAwaitCleanupLine !== undefined
  const meta = asyncViolationMeta(scan, awaitLine)
  pushOb(unit, {
    ruleId: "svelte/effect-async-tracking-loss",
    file: unit.file,
    line: meta.line,
    status: "violation",
    subject: scan.postAwaitReads[0]?.name ?? `$effect@${effectLine}`,
    message: `$effect ${meta.kindMsg} after await (line ${awaitLine}), where Svelte 5 no longer tracks dependencies or teardown.`,
    counterexample: `await at line ${awaitLine} exits SyncPreAwait -> ${meta.kindMsg} at line ${meta.line} -> !AsyncBoundarySafe(${scan.preAwaitReads}, ${scan.postAwaitReads.length}, ${postCleanup}).`,
    detail: { kind: "async-boundary", preAwaitReads: scan.preAwaitReads, postAwaitReads: scan.postAwaitReads.length, postAwaitCleanup: postCleanup },
  })
}
const reportAsyncScan = (unit: ExtractUnit, scan: AsyncScanResult, effectLine: number): void => {
  if (scan.awaitLine === undefined) return
  if (scan.postAwaitReads.length === 0 && scan.postAwaitCleanupLine === undefined)
    return pushOb(unit, {
      ruleId: "svelte/effect-async-tracking-loss",
      file: unit.file,
      line: scan.awaitLine,
      status: "safe",
      subject: `$effect@${effectLine}`,
      message: "All rune reads in async $effect occur before await.",
      detail: { kind: "async-boundary", preAwaitReads: scan.preAwaitReads, postAwaitReads: 0, postAwaitCleanup: false },
    })
  pushAsyncViolation(unit, scan, effectLine, scan.awaitLine)
}
const scanAsyncTarget = (unit: ExtractUnit, target: import("typescript").FunctionLikeDeclarationBase, effectLine: number): void => {
  if (target.body !== undefined) reportAsyncScan(unit, scanAsyncBody(unit, target.body), effectLine)
}
const checkEffectAsync = (unit: ExtractUnit, fn: import("typescript").FunctionLikeDeclarationBase, effectLine: number): void => {
  if (fn.body === undefined) return
  const targets = isAsyncFn(unit.ts, fn) ? [fn] : findAsyncIifes(unit.ts, fn.body)
  for (const target of targets) scanAsyncTarget(unit, target, effectLine)
}

const toCheckUnit = (unit: ExtractUnit): SvelteCheckUnit => ({
  file: unit.file,
  ts: unit.ts,
  stateVars: unit.bindings.stateVars,
  rawStateVars: unit.bindings.rawStateVars,
  getLine: (node) => getLine(unit, node),
  isFn,
  writeOrMutTarget,
  inPlaceTarget,
  pushOb: (ob) => pushOb(unit, ob),
})
const checkDerivedCall = (unit: ExtractUnit, call: import("typescript").CallExpression): void => checkSvelteDerivedCall(toCheckUnit(unit), call)
const checkRawBlock = (unit: ExtractUnit, block: N): void => checkSvelteRawBlock(toCheckUnit(unit), block)

const checkEffectCall = (unit: ExtractUnit, call: import("typescript").CallExpression): void => {
  const arg = call.arguments[0]
  if (arg === undefined || !isFn(unit.ts, arg) || arg.body === undefined) return
  const line = getLine(unit, call)
  checkEffectCycle(unit, arg.body, line)
  checkEffectCleanup(unit, arg, line)
  checkEffectAsync(unit, arg, line)
}
const visitCallNode = (unit: ExtractUnit, call: import("typescript").CallExpression): void => {
  const name = getCallName(unit.ts, call.expression) ?? ""
  if (EFFECT_RUNES.has(name)) checkEffectCall(unit, call)
  if (name === "$derived.by") checkDerivedCall(unit, call)
}
const walkAst = (unit: ExtractUnit): void => {
  checkRawBlock(unit, unit.sf)
  const visit = (node: N): void => {
    if (isFn(unit.ts, node) && node.body !== undefined) checkRawBlock(unit, node.body)
    if (unit.ts.isCallExpression(node)) visitCallNode(unit, node)
    unit.ts.forEachChild(node, visit)
  }
  visit(unit.sf)
}
const hasAnyRune = (b: RuneBindings): boolean => b.stateVars.size > 0 || b.rawStateVars.size > 0 || b.derivedDeps.size > 0
const extractFromSource = (ts: TS, file: string, code: string, kind: import("typescript").ScriptKind, mapLine: (l: number) => number, out: SvelteObligation[]): void => {
  const sf = ts.createSourceFile(file, code, ts.ScriptTarget.Latest, true, kind)
  const bindings = collectRuneBindings(ts, sf)
  if (hasAnyRune(bindings)) walkAst({ file, sf, ts, mapLine, bindings, out })
}

const extractSfc = (ts: TS, file: string, code: string, out: SvelteObligation[]): void =>
  extractSvelteScripts(code).forEach((b) => extractFromSource(ts, file, b.code, b.scriptKind === "ts" ? ts.ScriptKind.TS : ts.ScriptKind.JS, (l) => mapScriptLineToSfc(b, l), out))

/** Extract Svelte 5 rune obligations from a `.svelte` SFC, `.svelte.ts`/`.svelte.js` module, or `.ts` file with rune calls. */
export const extractSvelteObligations = (ts: TS, file: string, code: string): readonly SvelteObligation[] => {
  const out: SvelteObligation[] = []
  if (isSvelteSfcPath(file)) {
    extractSfc(ts, file, code, out)
    return out
  }
  extractFromSource(ts, file, code, file.endsWith(".js") ? ts.ScriptKind.JS : ts.ScriptKind.TS, (l) => l, out)
  return out
}
