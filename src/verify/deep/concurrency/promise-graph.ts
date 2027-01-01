// Bounded 2-invocation DPOR async race verifier over extracted async CFGs and inter-procedural AbortSignal call graphs.
import { computeDigest, mintEngineReceipt, type EngineReceipt, type ProofLevel, type TrustBoundaryItem } from "../../../receipt"
import { lineOf, parseSourceFile } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import {
  refinePromiseGraphWithSmt,
  refineSignalDropWithSmt,
  runAbortDpor,
  runFinallyDpor,
  runSignalDpor,
  runStaleDpor,
  type AsyncFnFacts,
  type PromiseGraphFinding,
  type PromiseGraphFindingCode,
  type SignalDropSite,
} from "./promise-graph-dpor"
import type { ConcurrencySmtOptions } from "./interleaving-z3"

export type { PromiseGraphFinding, PromiseGraphFindingCode }

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface PromiseGraphOptions extends ConcurrencySmtOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
}
export interface PromiseGraphReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly exploredInterleavings: number
  readonly findings: readonly PromiseGraphFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "External helper cancellation",
    reason: "Inter-procedural AbortSignal call-graph reachability inspects calls to fetch/axios and local helpers in the same module.",
    mitigation: "Thread AbortSignal through external API wrappers to leaf network calls.",
  },
  {
    surface: "Bounded 2-invocation DPOR",
    reason: "Model checks two overlapping async invocations (R1 and R2) per extracted handler CFG.",
    mitigation: "Use monotonic reqId epochs or AbortController with AbortError guards in every async handler.",
  },
]

interface CallEdge {
  readonly callee: string
  readonly line: number
  readonly passesSignal: boolean
}
interface HelperSummary {
  readonly name: string
  readonly signalParamName: string | undefined
  readonly leafFetches: readonly CallEdge[]
  readonly helperCalls: readonly CallEdge[]
}

const isAsyncNode = (ts: TsModule, n: TsNode): boolean => ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
const isLoadingSetter = (name: string): boolean => /^set(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching)$/.test(name)
const isErrorSetter = (name: string): boolean => /^set(?:Err|Error|Failure|ErrorMsg|ErrorMessage)$/.test(name)
const isDirectFetchName = (name: string): boolean => name === "fetch" || name === "window.fetch" || /\baxios\.\w+$/.test(name)
const hasEpochGuardText = (text: string): boolean =>
  (/\b(reqId|requestId|epoch|seq|version|callId|gen|generation|latestReq|currentId|token)\b/i.test(text) || /\b\w*Ref\.current\b/.test(text)) && /!==|===|!=|==|<|>/.test(text)
const hasAbortFlagText = (text: string): boolean =>
  /\b(?:signal|controller|ac|abortController)(?:\.signal)?\??\.aborted\b|\bcancelled\b|\bcanceled\b|\bif\s*\(\s*!\s*(?:current|isCurrent|isActive|isMounted|mounted|alive)\s*\(\s*\)\s*\)\s*return\b|\bif\s*\(\s*(?:closed|disposed|unmounted|stale)\s*\)\s*return\b/.test(
    text
  )

const NON_STATE_SETTER_NAMES = new Set(
  "setTimeout setInterval setImmediate setStringAsync setItem setItemAsync setAttribute setAttributeNS setHeader setHeaders setProperty setSelectionRange setCookie setPrototypeOf setViewport setPosition setRemoteDescription setLocalDescription setTime setDate setFullYear setMonth setHours setMinutes setSeconds setMilliseconds setPlaybackRate setVolume".split(
    " "
  )
)
const NON_STATE_SETTER_RE =
  /Async$|^set(?:Item|Attribute|Header|Property|SelectionRange|Uint|Int|Float|Big|UTC|LoggedInUserId|UserId|UserProperties|SuperProperties|Tag|Tags|Context|Extra|Level|Fingerprint|Breadcrumb|Analytics|Telemetry|Sentry|Posthog)/
const GUARD_REF_RE = /^(?:reqId|requestId|epoch|seq|inFlight|pending|active|mounted|unmounted|cancel|abort|controller|timer|timeout|submitting|loading|busy|lock|closed)/i
const HOOK_SETTER_CALLEES = new Set(["useState", "useReducer", "React.useState", "React.useReducer"])

interface ModuleBindings {
  readonly hookSetters: ReadonlySet<string>
  readonly importedIds: ReadonlySet<string>
  readonly localFnIds: ReadonlySet<string>
}

const isNonStateSetterName = (name: string): boolean => NON_STATE_SETTER_NAMES.has(name) || NON_STATE_SETTER_RE.test(name)

const recordNamedBindings = (ts: TsModule, nb: import("typescript").NamedImportBindings, out: Set<string>): void => {
  if (ts.isNamespaceImport(nb)) out.add(nb.name.text)
  else for (const el of nb.elements) out.add(el.name.text)
}

const recordImportBindings = (ts: TsModule, clause: import("typescript").ImportClause, out: Set<string>): void => {
  if (clause.name !== undefined) out.add(clause.name.text)
  if (clause.namedBindings !== undefined) recordNamedBindings(ts, clause.namedBindings, out)
}

const getSecondArrayBindingId = (ts: TsModule, pat: import("typescript").ArrayBindingPattern): string | undefined => {
  const second = pat.elements[1]
  return second !== undefined && ts.isBindingElement(second) && ts.isIdentifier(second.name) ? second.name.text : undefined
}

const isHookSetterInit = (ts: TsModule, sf: TsSourceFile, init: import("typescript").Expression | undefined): boolean =>
  init !== undefined && ts.isCallExpression(init) && HOOK_SETTER_CALLEES.has(init.expression.getText(sf))

const getHookSetterName = (ts: TsModule, sf: TsSourceFile, decl: import("typescript").VariableDeclaration): string | undefined =>
  ts.isArrayBindingPattern(decl.name) && isHookSetterInit(ts, sf, decl.initializer) ? getSecondArrayBindingId(ts, decl.name) : undefined

const getFirstFnParamId = (ts: TsModule, arg: import("typescript").Expression | undefined): string | undefined => {
  if (!isFnExprNode(ts, arg)) return undefined
  const p0 = arg.parameters[0]
  return p0 !== undefined && ts.isIdentifier(p0.name) ? p0.name.text : undefined
}

const getZustandSetterParam = (ts: TsModule, call: import("typescript").CallExpression): string | undefined =>
  ts.isIdentifier(call.expression) && call.expression.text === "create" ? getFirstFnParamId(ts, call.arguments[0]) : undefined

const isFnExprNode = (ts: TsModule, expr: import("typescript").Expression | undefined): expr is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  expr !== undefined && (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr))

const isLocalFnVar = (ts: TsModule, decl: import("typescript").VariableDeclaration): boolean => ts.isIdentifier(decl.name) && isFnExprNode(ts, decl.initializer)

const recordVarBinding = (ts: TsModule, sf: TsSourceFile, decl: import("typescript").VariableDeclaration, hookSetters: Set<string>, localFnIds: Set<string>): void => {
  const hs = getHookSetterName(ts, sf, decl)
  if (hs !== undefined) hookSetters.add(hs)
  else if (isLocalFnVar(ts, decl)) localFnIds.add((decl.name as import("typescript").Identifier).text)
}

const recordCallBinding = (ts: TsModule, call: import("typescript").CallExpression, hookSetters: Set<string>): void => {
  const zs = getZustandSetterParam(ts, call)
  if (zs !== undefined) hookSetters.add(zs)
}

const recordDeclNode = (ts: TsModule, n: TsNode, importedIds: Set<string>): void => {
  if (ts.isImportDeclaration(n) && n.importClause !== undefined) recordImportBindings(ts, n.importClause, importedIds)
}

const recordFnDeclNode = (ts: TsModule, n: TsNode, localFnIds: Set<string>): void => {
  if (ts.isFunctionDeclaration(n) && n.name !== undefined) localFnIds.add(n.name.text)
}

const collectModuleBindings = (ts: TsModule, sf: TsSourceFile): ModuleBindings => {
  const hookSetters = new Set<string>()
  const importedIds = new Set<string>()
  const localFnIds = new Set<string>()
  const visit = (n: TsNode): void => {
    recordDeclNode(ts, n, importedIds)
    recordFnDeclNode(ts, n, localFnIds)
    if (ts.isVariableDeclaration(n)) recordVarBinding(ts, sf, n, hookSetters, localFnIds)
    else if (ts.isCallExpression(n)) recordCallBinding(ts, n, hookSetters)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return { hookSetters, importedIds, localFnIds }
}

const isBoolOrNullKeyword = (ts: TsModule, k: import("typescript").SyntaxKind): boolean =>
  k === ts.SyntaxKind.TrueKeyword || k === ts.SyntaxKind.FalseKeyword || k === ts.SyntaxKind.NullKeyword

const isKeywordOrUndefLiteral = (ts: TsModule, arg: import("typescript").Expression): boolean =>
  isBoolOrNullKeyword(ts, arg.kind) || (ts.isIdentifier(arg) && arg.text === "undefined")

const isPrimitiveLiteralArg = (ts: TsModule, arg: import("typescript").Expression): boolean =>
  ts.isStringLiteral(arg) || ts.isNumericLiteral(arg) || ts.isNoSubstitutionTemplateLiteral(arg) || isKeywordOrUndefLiteral(ts, arg)

const hasDynamicArg = (ts: TsModule, args: import("typescript").NodeArray<import("typescript").Expression>): boolean =>
  args.length > 0 && args.some((a) => !isPrimitiveLiteralArg(ts, a))

const matchPropertySetterCall = (ts: TsModule, sf: TsSourceFile, expr: import("typescript").PropertyAccessExpression): string | undefined => {
  const prop = expr.name.text
  if (prop === "setState") return expr.getText(sf)
  return prop === "set" && /store/i.test(expr.expression.getText(sf)) ? expr.getText(sf) : undefined
}

const isCandidateFreeSetter = (name: string, bindings: ModuleBindings): boolean => /^set[A-Z]\w*$/.test(name) && !bindings.importedIds.has(name) && !bindings.localFnIds.has(name)

const isExcludedSetter = (name: string): boolean => isNonStateSetterName(name) || isLoadingSetter(name) || isErrorSetter(name)

const matchIdentifierSetterCall = (name: string, bindings: ModuleBindings): string | undefined => {
  if (isExcludedSetter(name)) return undefined
  if (bindings.hookSetters.has(name)) return name
  return bindings.hookSetters.size === 0 && isCandidateFreeSetter(name, bindings) ? name : undefined
}

const matchStateWriteCall = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression, bindings: ModuleBindings): string | undefined => {
  if (!hasDynamicArg(ts, call.arguments)) return undefined
  if (ts.isPropertyAccessExpression(call.expression)) return matchPropertySetterCall(ts, sf, call.expression)
  return ts.isIdentifier(call.expression) ? matchIdentifierSetterCall(call.expression.text, bindings) : undefined
}

const isDataRefCurrent = (base: string, prop: string): boolean => prop === "current" && /Ref$/.test(base) && !GUARD_REF_RE.test(base)

const matchStateTargetProp = (base: string, prop: string): string | undefined => {
  if (base === "this.state") return `${base}.${prop}`
  return isDataRefCurrent(base, prop) ? `${base}.current` : undefined
}

const matchStateAssign = (ts: TsModule, sf: TsSourceFile, bin: import("typescript").BinaryExpression): string | undefined => {
  if (bin.operatorToken.kind !== ts.SyntaxKind.EqualsToken || isPrimitiveLiteralArg(ts, bin.right)) return undefined
  return ts.isPropertyAccessExpression(bin.left) ? matchStateTargetProp(bin.left.expression.getText(sf), bin.left.name.text) : undefined
}

const argMatchesSignal = (text: string, sigNames: ReadonlySet<string>): boolean => /\bsignal\b/.test(text) || [...sigNames].some((name) => text.includes(name))

const callHasSignalArg = (sf: TsSourceFile, call: import("typescript").CallExpression, sigNames: ReadonlySet<string>): boolean =>
  call.arguments.some((arg) => argMatchesSignal(arg.getText(sf), sigNames))

const findSignalParam = (sf: TsSourceFile, params: readonly import("typescript").ParameterDeclaration[]): string | undefined =>
  params.find((p) => /signal/i.test(p.name.getText(sf)) || /AbortSignal/.test(p.type?.getText(sf) ?? ""))?.name.getText(sf)

const collectHelpers = (ts: TsModule, sf: TsSourceFile): Map<string, HelperSummary> => {
  const out = new Map<string, HelperSummary>()
  const add = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode): void => {
    const signalParamName = findSignalParam(sf, params)
    const sigSet = new Set(signalParamName !== undefined ? [signalParamName] : [])
    const leafFetches: CallEdge[] = []
    const helperCalls: CallEdge[] = []
    const walk = (n: TsNode): void => {
      if (ts.isCallExpression(n)) {
        const edge: CallEdge = { callee: n.expression.getText(sf), line: lineOf(sf, n), passesSignal: callHasSignalArg(sf, n, sigSet) }
        ;(isDirectFetchName(edge.callee) ? leafFetches : helperCalls).push(edge)
      }
      ts.forEachChild(n, walk)
    }
    walk(body)
    out.set(name, { name, signalParamName, leafFetches, helperCalls })
  }
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) add(n.name.text, n.parameters, n.body)
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer))) {
      add(n.name.text, n.initializer.parameters, n.initializer.body)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

const findControllers = (ts: TsModule, sf: TsSourceFile, scope: TsNode): string[] => {
  const out: string[] = []
  const isAcNew = (rhs: TsNode): boolean => ts.isNewExpression(rhs) && rhs.expression.getText(sf) === "AbortController"
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && isAcNew(n.initializer)) out.push(n.name.text)
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && isAcNew(n.right)) out.push(n.left.getText(sf))
    ts.forEachChild(n, visit)
  }
  visit(scope)
  return out
}

const traceHelperSignalDrop = (name: string, helpers: ReadonlyMap<string, HelperSummary>, visited: Set<string>, chain: readonly string[]): SignalDropSite | undefined => {
  if (visited.has(name)) return undefined
  visited.add(name)
  const info = helpers.get(name)
  if (!info?.signalParamName) return undefined
  const leafDrop = info.leafFetches.find((f) => !f.passesSignal)
  if (leafDrop)
    return {
      line: leafDrop.line,
      chain: [...chain, name, leafDrop.callee].join(" -> "),
      leafCallee: leafDrop.callee,
      isHelperDrop: true,
      helperName: name,
      signalParam: info.signalParamName,
    }
  for (const hc of info.helperCalls) {
    const calleeInfo = helpers.get(hc.callee)
    if (calleeInfo === undefined) continue
    if (!hc.passesSignal) {
      if (calleeInfo.signalParamName !== undefined || calleeInfo.leafFetches.length > 0) {
        return { line: hc.line, chain: [...chain, name, hc.callee].join(" -> "), leafCallee: hc.callee, isHelperDrop: true, helperName: name, signalParam: info.signalParamName }
      }
      continue
    }
    const nested = traceHelperSignalDrop(hc.callee, helpers, visited, [...chain, name])
    if (nested) return nested
  }
  return undefined
}

const collectSignalVars = (ts: TsModule, sf: TsSourceFile, scope: TsNode, sigNames: ReadonlySet<string>): Set<string> => {
  const vars = new Set<string>(sigNames)
  const walk = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && argMatchesSignal(n.initializer.getText(sf), vars)) vars.add(n.name.text)
    ts.forEachChild(n, walk)
  }
  walk(scope)
  return vars
}

const collectSignalDrops = (ts: TsModule, sf: TsSourceFile, body: TsNode, controllers: readonly string[], helpers: ReadonlyMap<string, HelperSummary>): SignalDropSite[] => {
  if (controllers.length === 0) return []
  const sigNames = collectSignalVars(ts, sf, body, new Set(controllers.map((c) => `${c}.signal`)))
  const drops: SignalDropSite[] = []
  const walk = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const callee = n.expression.getText(sf)
      const passes = callHasSignalArg(sf, n, sigNames)
      const helper = helpers.get(callee)
      if (isDirectFetchName(callee) && !passes) drops.push({ line: lineOf(sf, n), chain: `${controllers[0]}.abort() -> ${callee}`, leafCallee: callee, isHelperDrop: false })
      else if (helper?.signalParamName) {
        if (!passes) drops.push({ line: lineOf(sf, n), chain: `${controllers[0]}.abort() -> ${callee} (missing signal arg)`, leafCallee: callee, isHelperDrop: false })
        else {
          const inner = traceHelperSignalDrop(callee, helpers, new Set(), [`${controllers[0]}.signal`])
          if (inner) drops.push(inner)
        }
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(body)
  return drops
}

const findAwaitStateWrite = (ts: TsModule, sf: TsSourceFile, body: TsNode, sigNames: ReadonlySet<string>, bindings: ModuleBindings) => {
  let seenAwait = false
  let passesSig = false
  let hit: { readonly line: number; readonly setter: string; readonly passesSignal: boolean } | undefined
  const walk = (n: TsNode): void => {
    if (hit) return
    if (n !== body && (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)) && isAsyncNode(ts, n)) return
    if (ts.isAwaitExpression(n)) {
      walk(n.expression)
      if (ts.isCallExpression(n.expression)) {
        seenAwait = true
        passesSig = callHasSignalArg(sf, n.expression, sigNames)
      }
      return
    }
    if (seenAwait && ts.isCallExpression(n)) {
      const setter = matchStateWriteCall(ts, sf, n, bindings)
      if (setter !== undefined) hit = { line: lineOf(sf, n), setter, passesSignal: passesSig }
    } else if (seenAwait && ts.isBinaryExpression(n)) {
      const target = matchStateAssign(ts, sf, n)
      if (target !== undefined) hit = { line: lineOf(sf, n), setter: target, passesSignal: passesSig }
    }
    ts.forEachChild(n, walk)
  }
  walk(body)
  return hit
}

const findFinallyClear = (ts: TsModule, sf: TsSourceFile, body: TsNode, bodyText: string): { readonly line: number } | undefined => {
  if (!/\bset(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching)\s*\(\s*true\s*\)|\bloading\s*:\s*true\b/.test(bodyText)) return undefined
  let hit: { readonly line: number; readonly text: string } | undefined
  const checkFin = (n: TsNode): void => {
    if (!ts.isTryStatement(n) || !n.finallyBlock) return
    const text = n.finallyBlock.getText(sf)
    if (/\bset(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching)\s*\(\s*false\s*\)|\bloading\s*:\s*false\b/.test(text)) hit = { line: lineOf(sf, n.finallyBlock), text }
  }
  const walk = (n: TsNode): void => {
    if (!hit) checkFin(n)
    ts.forEachChild(n, walk)
  }
  walk(body)
  if (hit === undefined) return undefined
  const isGuarded = (t: string): boolean => /===\s*0|==\s*0|<=\s*0|!\s*\w*(?:inFlight|pending|active)/i.test(t) || hasEpochGuardText(t) || hasAbortFlagText(t)
  return isGuarded(hit.text) ? undefined : { line: hit.line }
}

const findCatchSetError = (ts: TsModule, sf: TsSourceFile, body: TsNode) => {
  let hit: { readonly line: number; readonly guarded: boolean } | undefined
  const walk = (n: TsNode): void => {
    if (!hit && ts.isCatchClause(n)) {
      const text = n.block.getText(sf)
      if (/\bset(?:Err|Error|Failure|ErrorMsg|ErrorMessage)\s*\(|\bset(?:State)?\s*\(\s*\{[^}]*\berror\s*:/.test(text)) {
        hit = { line: lineOf(sf, n), guarded: /AbortError|\bsignal\??\.aborted\b|\bDOMException\b/.test(text) }
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(body)
  return hit
}

const extractAsyncFacts = (
  ts: TsModule,
  sf: TsSourceFile,
  body: TsNode,
  moduleHasAbort: boolean,
  helpers: ReadonlyMap<string, HelperSummary>,
  bindings: ModuleBindings
): AsyncFnFacts => {
  const bodyText = body.getText(sf)
  const controllers = findControllers(ts, sf, body)
  const sigNames = new Set(controllers.map((c) => `${c}.signal`))
  if (/\bsignal\b/.test(bodyText)) sigNames.add("signal")
  const finallyClear = findFinallyClear(ts, sf, body, bodyText)
  const catchHit = findCatchSetError(ts, sf, body)
  const awaitWrite = findAwaitStateWrite(ts, sf, body, sigNames, bindings)
  return {
    hasAbortContext: controllers.length > 0 || moduleHasAbort,
    hasEpochGuard: hasEpochGuardText(bodyText),
    hasAbortFlagGuard: hasAbortFlagText(bodyText),
    hasInFlightGuard: /\b(?:inFlight|pendingCount|activeCount|activeRequests)(?:Ref)?\b/i.test(bodyText) && !finallyClear,
    hasAbortErrorGuard: catchHit?.guarded ?? true,
    ...(awaitWrite ? { awaitWrite } : {}),
    ...(finallyClear ? { finallyClear } : {}),
    ...(catchHit ? { catchSetError: { line: catchHit.line } } : {}),
    signalDrops: collectSignalDrops(ts, sf, body, controllers, helpers),
  }
}

/**
 * Analyze async handlers, callbacks, thunks, and effects with bounded 2-invocation
 * DPOR over extracted async CFGs and inter-procedural AbortSignal call graphs.
 */
export const verifyPromiseGraph = async (source: string, opts: PromiseGraphOptions = {}): Promise<PromiseGraphReport> => {
  const ts = await loadTypeScript()
  if (!ts) {
    return {
      ok: false,
      proofLevel: "bounded-model-checked",
      exploredInterleavings: 0,
      findings: [
        { code: "stale-response-overwrite", severity: "warning", line: 1, level: "bounded-model-checked", message: "TypeScript compiler unavailable", witness: "missing-ts" },
      ],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "async.tsx"
  const sf = opts.sourceFile ?? parseSourceFile(ts, fileName, source)
  const helpers = collectHelpers(ts, sf)
  const bindings = collectModuleBindings(ts, sf)
  const modText = sf.getFullText()
  const moduleHasAbort = /\bnew\s+AbortController\s*\(|\buseRef\s*<\s*AbortController/.test(modText) && /\babort\s*\(/.test(modText)
  const findings: PromiseGraphFinding[] = []
  const smtReceipts: EngineReceipt[] = []
  const reportedSig = new Set<number>()
  let explored = 0
  let usedSmt = false
  const fns: import("typescript").FunctionLikeDeclarationBase[] = []
  const isFn = (n: TsNode): n is import("typescript").FunctionLikeDeclarationBase =>
    ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)
  const visit = (n: TsNode): void => {
    if (isFn(n) && isAsyncNode(ts, n) && n.body) fns.push(n)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  for (const fn of fns) {
    if (!fn.body) continue
    const f = extractAsyncFacts(ts, sf, fn.body, moduleHasAbort, helpers, bindings)
    const fnFindings: PromiseGraphFinding[] = []
    for (const r of [runStaleDpor(f), runFinallyDpor(f), runAbortDpor(f)]) {
      explored += r.explored
      if (r.finding) fnFindings.push(r.finding)
    }
    const smtRes = await refinePromiseGraphWithSmt(f, fnFindings, opts)
    usedSmt ||= smtRes.usedSmt
    smtReceipts.push(...smtRes.receipts)
    findings.push(...smtRes.findings)
    for (const drop of f.signalDrops) {
      if (reportedSig.has(drop.line)) continue
      reportedSig.add(drop.line)
      const sr = runSignalDpor(drop)
      explored += sr.explored
      const refined = await refineSignalDropWithSmt(drop, sr.finding, opts)
      usedSmt ||= refined.usedSmt
      if (refined.finding) findings.push(refined.finding)
    }
  }
  const ok = findings.every((f) => f.severity !== "error")
  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "bounded-model-checked"
  const mcReceipts: EngineReceipt[] =
    ok && explored > 0 && smtReceipts.length === 0
      ? [
          mintEngineReceipt({
            ruleId: "screenproof/promise-graph",
            engine: "model-checker",
            status: "proved",
            queryDigest: computeDigest(`${fileName}:${explored}`),
            assertionCount: explored,
          }),
        ]
      : []
  return { ok, proofLevel, exploredInterleavings: explored, findings, receipts: [...smtReceipts, ...mcReceipts], trustBoundary: TRUST_BOUNDARY }
}
