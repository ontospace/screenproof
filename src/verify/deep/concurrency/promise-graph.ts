// lemmascript-exempt(io-adapter): Bounded 2-invocation DPOR async race verifier over extracted async CFGs and inter-procedural AbortSignal call graphs.
import { computeDigest, mintEngineReceipt, type EngineReceipt, type ProofLevel, type TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import {
  runAbortDpor,
  runFinallyDpor,
  runSignalDpor,
  runStaleDpor,
  type AsyncFnFacts,
  type PromiseGraphFinding,
  type PromiseGraphFindingCode,
  type SignalDropSite,
} from "./promise-graph-dpor"

export type { PromiseGraphFinding, PromiseGraphFindingCode }

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface PromiseGraphOptions {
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

const lineOf = (sf: TsSourceFile, n: TsNode): number => sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1
const isAsyncNode = (ts: TsModule, n: TsNode): boolean => ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
const isStateSetter = (name: string): boolean => /^set[A-Z]\w*$|^set$/.test(name)
const isLoadingSetter = (name: string): boolean => /^set(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching)$/.test(name)
const isErrorSetter = (name: string): boolean => /^set(?:Err|Error|Failure|ErrorMsg|ErrorMessage)$/.test(name)
const isDirectFetchName = (name: string): boolean => name === "fetch" || name === "window.fetch" || /\baxios\.\w+$/.test(name)
const hasEpochGuardText = (text: string): boolean =>
  /\b(reqId|requestId|epoch|seq|version|callId|gen|generation|latestReq|currentId|token)\b/i.test(text) && /!==|===|!=|==|<|>/.test(text)
const hasAbortFlagText = (text: string): boolean => /\b(?:signal|controller|ac|abortController)(?:\.signal)?\??\.aborted\b|\bcancelled\b|\bcanceled\b/.test(text)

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
    if (!helpers.has(hc.callee)) continue
    if (!hc.passesSignal)
      return { line: hc.line, chain: [...chain, name, hc.callee].join(" -> "), leafCallee: hc.callee, isHelperDrop: true, helperName: name, signalParam: info.signalParamName }
    const nested = traceHelperSignalDrop(hc.callee, helpers, visited, [...chain, name])
    if (nested) return nested
  }
  return undefined
}

const collectSignalDrops = (ts: TsModule, sf: TsSourceFile, body: TsNode, controllers: readonly string[], helpers: ReadonlyMap<string, HelperSummary>): SignalDropSite[] => {
  if (controllers.length === 0) return []
  const sigNames = new Set(controllers.map((c) => `${c}.signal`))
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

const getCalleeName = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression): string =>
  ts.isIdentifier(call.expression) ? call.expression.text : ts.isPropertyAccessExpression(call.expression) ? call.expression.name.text : call.expression.getText(sf)

const findAwaitStateWrite = (ts: TsModule, sf: TsSourceFile, body: TsNode, sigNames: ReadonlySet<string>) => {
  let seenAwait = false
  let passesSig = false
  let hit: { readonly line: number; readonly setter: string; readonly passesSignal: boolean } | undefined
  const walk = (n: TsNode): void => {
    if (hit) return
    if (ts.isAwaitExpression(n) && ts.isCallExpression(n.expression)) {
      seenAwait = true
      passesSig = callHasSignalArg(sf, n.expression, sigNames)
    }
    if (seenAwait && ts.isCallExpression(n)) {
      const callee = getCalleeName(ts, sf, n)
      if (isStateSetter(callee) && !isLoadingSetter(callee) && !isErrorSetter(callee)) hit = { line: lineOf(sf, n), setter: callee, passesSignal: passesSig }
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
      if (/\bset(?:Err|Error|Failure|ErrorMsg|ErrorMessage)\s*\(|\berror\s*:/.test(text)) {
        hit = { line: lineOf(sf, n), guarded: /AbortError|\bsignal\??\.aborted\b|\bDOMException\b/.test(text) }
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(body)
  return hit
}

const extractAsyncFacts = (ts: TsModule, sf: TsSourceFile, body: TsNode, moduleHasAbort: boolean, helpers: ReadonlyMap<string, HelperSummary>): AsyncFnFacts => {
  const bodyText = body.getText(sf)
  const controllers = findControllers(ts, sf, body)
  const sigNames = new Set(controllers.map((c) => `${c}.signal`))
  if (/\bsignal\b/.test(bodyText)) sigNames.add("signal")
  const finallyClear = findFinallyClear(ts, sf, body, bodyText)
  const catchHit = findCatchSetError(ts, sf, body)
  const awaitWrite = findAwaitStateWrite(ts, sf, body, sigNames)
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
  const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const helpers = collectHelpers(ts, sf)
  const modText = sf.getFullText()
  const moduleHasAbort = /\bnew\s+AbortController\s*\(|\buseRef\s*<\s*AbortController/.test(modText) && /\babort\s*\(/.test(modText)
  const findings: PromiseGraphFinding[] = []
  const reportedSig = new Set<number>()
  let explored = 0
  const isFn = (n: TsNode): n is import("typescript").FunctionLikeDeclarationBase =>
    ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)
  const visit = (n: TsNode): void => {
    if (isFn(n) && isAsyncNode(ts, n) && n.body) {
      const f = extractAsyncFacts(ts, sf, n.body, moduleHasAbort, helpers)
      for (const r of [runStaleDpor(f), runFinallyDpor(f), runAbortDpor(f)]) {
        explored += r.explored
        if (r.finding) findings.push(r.finding)
      }
      for (const drop of f.signalDrops) {
        if (reportedSig.has(drop.line)) continue
        reportedSig.add(drop.line)
        const sr = runSignalDpor(drop)
        explored += sr.explored
        if (sr.finding) findings.push(sr.finding)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  const ok = findings.every((f) => f.severity !== "error")
  const receipts: EngineReceipt[] =
    ok && explored > 0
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
  return { ok, proofLevel: "bounded-model-checked", exploredInterleavings: explored, findings, receipts, trustBoundary: TRUST_BOUNDARY }
}
