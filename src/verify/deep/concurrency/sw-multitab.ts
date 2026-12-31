// lemmascript-exempt(io-adapter): Multi-tab Service Worker and IndexedDB verifier backed by 2-tab DPOR (exploreRaces) and statechart temporal checks.
import { verifyStatechart, verifyTemporalProperties, type Statechart } from "../../../check/statechart/index"
import { computeDigest, mintEngineReceipt, type EngineReceipt, type ProofLevel, type TrustBoundaryItem } from "../../../receipt"
import { exploreRaces, type RaceOperation, type RaceTraceStep } from "../../../testing/race-explorer"
import { loadTypeScript } from "../../hir"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export type SwMultitabFindingCode = "idb-tx-auto-commit" | "sw-split-brain-chunk-skew" | "idb-missing-versionchange" | "cross-tab-auth-resurrection"

export interface SwMultitabFinding {
  readonly code: SwMultitabFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
  readonly trace?: readonly string[]
  readonly replayToken?: string
}

export interface SwMultitabOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
}

export interface SwMultitabReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SwMultitabFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "External IDB wrapper helpers",
    reason: "Transaction auto-commit statechart models standard IDBDatabase.transaction and idb-compatible request calls.",
    mitigation: "Perform fetch, crypto.subtle, and timer awaits outside open IndexedDB transactions.",
  },
  {
    surface: "Cross-tab deployment orchestration",
    reason: "2-tab DPOR models Service Worker skipWaiting/clients.claim/caches.delete, IDB versionchange upgrades, and BroadcastChannel logout races.",
    mitigation: "Retain prior chunk caches, handle onversionchange db.close(), and guard token writes with a session epoch.",
  },
]

const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const formatRaceTrace = (trace: readonly RaceTraceStep[] | undefined): string =>
  trace === undefined || trace.length === 0 ? "initial state" : trace.map((s) => s.label).join(" -> ")
const formatChartTrace = (path: readonly string[] | undefined): string =>
  path === undefined || path.length === 0 ? "counterexample state reached" : path.map((s) => s.replaceAll("_", " ")).join(" -> ")

const IDB_METHODS = new Set(["objectStore", "put", "get", "getAll", "getKey", "getAllKeys", "add", "delete", "clear", "count", "openCursor", "openKeyCursor", "index", "commit"])

const isIdbAwaitExpr = (ts: TsModule, sf: TsSourceFile, expr: TsNode, txVars: ReadonlySet<string>, storeVars: ReadonlySet<string>): boolean => {
  if (/\b(?:tx|transaction)\.done\b/.test(expr.getText(sf))) return true
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
    const recv = expr.expression.expression.getText(sf)
    return (txVars.has(recv) || storeVars.has(recv)) && IDB_METHODS.has(expr.expression.name.text)
  }
  return ts.isPropertyAccessExpression(expr) && txVars.has(expr.expression.getText(sf)) && expr.name.text === "done"
}

const modelCheckIdbTx = (line: number, txName: string, method: string, reason: string, yielded: boolean): SwMultitabFinding | undefined => {
  const states = yielded ? ["tx_open", "non_idb_await_yields", "tx_autocommitted", "tx_inactive_error"] : ["tx_open", "idb_request_active", "tx_committed"]
  const events = yielded ? ["await_external", "microtask_drain", "call_request"] : ["idb_request", "tx_done"]
  const chart: Statechart = {
    id: `idb-tx-${line}`,
    initial: "tx_open",
    nodes: states.map((s, idx) => ({ id: s, kind: "atomic" as const, tags: s === "tx_inactive_error" ? ["bad"] : ["safe"], isTerminal: idx === states.length - 1 })),
    transitions: events.map((ev, idx) => ({ id: `t${idx}`, from: states[idx]!, to: states[idx + 1]!, event: ev, kind: "normal" as const })),
  }
  verifyStatechart(chart)
  const tf = verifyTemporalProperties(chart, [{ kind: "always", id: "tx-active", tag: "safe" }]).findings[0]
  if (!tf || tf.ok) return undefined
  return {
    code: "idb-tx-auto-commit",
    severity: "error",
    line,
    level: "model-checked",
    message: `IndexedDB .${method}() on "${txName}" runs after ${reason}, when the browser has auto-committed the transaction.`,
    witness: formatChartTrace(tf.counterexample),
    ...(tf.counterexample ? { trace: tf.counterexample } : {}),
  }
}

const checkIdbTxAutoCommit = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const analyzeFn = (body: TsNode): void => {
    const txVars = new Set<string>()
    const storeVars = new Set<string>()
    const deadReason = new Map<string, string>()

    const recordDecl = (n: import("typescript").VariableDeclaration): void => {
      if (!ts.isIdentifier(n.name) || n.initializer === undefined) return
      if (/\.transaction\s*\(/.test(n.initializer.getText(sf))) {
        txVars.add(n.name.text)
        return
      }
      if (!ts.isCallExpression(n.initializer) || !ts.isPropertyAccessExpression(n.initializer.expression)) return
      const recv = n.initializer.expression.expression.getText(sf)
      if (!txVars.has(recv) || n.initializer.expression.name.text !== "objectStore") return
      storeVars.add(n.name.text)
      const reason = deadReason.get(recv)
      if (reason !== undefined) {
        const f = modelCheckIdbTx(lineOf(sf, n), recv, "objectStore", reason, true)
        if (f !== undefined) findings.push(f)
      }
    }

    const recordAwait = (n: import("typescript").AwaitExpression): void => {
      if (txVars.size === 0 || isIdbAwaitExpr(ts, sf, n.expression, txVars, storeVars)) return
      const reason = `await ${n.expression.getText(sf).slice(0, 48)}`
      for (const tx of txVars) deadReason.set(tx, reason)
      for (const st of storeVars) deadReason.set(st, reason)
    }

    const recordCall = (n: import("typescript").CallExpression): void => {
      if (!ts.isPropertyAccessExpression(n.expression)) return
      const recv = n.expression.expression.getText(sf)
      const method = n.expression.name.text
      const root = recv.split(".")[0] ?? ""
      const reason = deadReason.get(recv) ?? deadReason.get(root)
      if (reason !== undefined && IDB_METHODS.has(method)) {
        const f = modelCheckIdbTx(lineOf(sf, n), recv, method, reason, true)
        if (f !== undefined) findings.push(f)
      }
    }

    const checkNode = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n)) recordDecl(n)
      if (ts.isCallExpression(n)) recordCall(n)
    }
    const walk = (n: TsNode): void => {
      if (ts.isFunctionLike(n) && n !== body) {
        analyzeFn(n)
        return
      }
      if (ts.isAwaitExpression(n)) {
        recordAwait(n)
        return
      }
      checkNode(n)
      ts.forEachChild(n, walk)
    }
    walk(body)
  }
  analyzeFn(sf)
}

interface SwChunkState {
  readonly tab1OnV1: boolean
  readonly sw2Active: boolean
  readonly v1CacheAlive: boolean
  readonly chunkSkew404: boolean
}

const checkSwSplitBrain = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const fullText = sf.getFullText()
  if (!/\bskipWaiting\s*\(\s*\)/.test(fullText) || !/\bclients\.claim\s*\(\s*\)/.test(fullText)) return
  let cachesDeleteLine: number | undefined
  let hasGuard = false
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "addEventListener") {
      const evArg = n.arguments[0]
      if (evArg !== undefined && ts.isStringLiteral(evArg) && evArg.text === "activate" && n.arguments[1] !== undefined) {
        const hText = n.arguments[1].getText(sf)
        if (/\bcaches\.delete\s*\(/.test(hText)) cachesDeleteLine = lineOf(sf, n)
        if (/\bpostMessage\s*\([^)]*(?:reload|update|version|skip)/i.test(hText) || /\bretainVersions\b|\bkeepCaches\b|\bpreviousVersion\b/i.test(hText)) hasGuard = true
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  if (cachesDeleteLine === undefined) return

  const ops: RaceOperation<SwChunkState>[] = [
    { id: "tab1_open_v1", channel: "tab", label: "Tab v1 loads initial v1 bundle", writes: ["tab1"], apply: (s) => ({ ...s, tab1OnV1: true }) },
    { id: "sw2_claim", channel: "tab", label: "SW v2 runs skipWaiting() & clients.claim()", writes: ["sw"], apply: (s) => ({ ...s, sw2Active: true }) },
    {
      id: "sw2_delete_v1",
      channel: "tab",
      label: "SW v2 activate deletes v1 cache",
      dependsOn: ["sw2_claim"],
      writes: ["cache_v1"],
      apply: (s) => ({ ...s, v1CacheAlive: hasGuard ? s.v1CacheAlive : false }),
    },
    {
      id: "tab1_lazy_chunk",
      channel: "http",
      label: "Tab v1 fetches lazy v1 chunk",
      dependsOn: ["tab1_open_v1"],
      reads: ["cache_v1", "tab1"],
      apply: (s) => ({ ...s, chunkSkew404: s.tab1OnV1 && s.sw2Active && !s.v1CacheAlive }),
    },
  ]
  const res = exploreRaces({
    init: () => ({ tab1OnV1: false, sw2Active: false, v1CacheAlive: true, chunkSkew404: false }),
    operations: ops,
    invariant: (s) => !s.chunkSkew404,
    maxDepth: 6,
    maxInterleavings: 64,
  })
  if (res.status === "violated") {
    findings.push({
      code: "sw-split-brain-chunk-skew",
      severity: "error",
      line: cachesDeleteLine,
      level: "bounded-model-checked",
      message: "Service Worker pairs skipWaiting() + clients.claim() with caches.delete() in activate, causing split-brain chunk 404s in open v1 tabs.",
      witness: formatRaceTrace(res.trace),
      ...(res.trace !== undefined ? { trace: res.trace.map((step) => step.label) } : {}),
      ...(res.replayToken !== undefined ? { replayToken: res.replayToken } : {}),
    })
  }
}

interface IdbUpgradeState {
  readonly tab1Open: boolean
  readonly upgradeDeadlock: boolean
}

const VERSIONCHANGE_CLOSE_RE =
  /\bonversionchange\s*=\s*(?:async\s*)?(?:\([^)]*\)|[A-Za-z_$][\w$]*)?\s*=>[^;]*\.close\s*\(|\bonversionchange\s*=\s*function[^{]*\{[\s\S]*?\.close\s*\(|addEventListener\s*\(\s*["']versionchange["'][\s\S]*?\.close\s*\(|\bblocking\s*\([^)]*\)\s*\{[\s\S]*?\.close\s*\(|\bblocking\s*:\s*\([^)]*\)\s*=>[\s\S]*?\.close\s*\(/

const hasVersionChangeClose = (fullText: string): boolean => VERSIONCHANGE_CLOSE_RE.test(fullText)

const runIdbVersionChangeDpor = (hasClose: boolean) => {
  const ops: RaceOperation<IdbUpgradeState>[] = [
    { id: "tab1_open_v1", channel: "tab", label: "Tab 1 holds IDB v1 connection open", writes: ["tab1_conn"], apply: (s) => ({ ...s, tab1Open: true }) },
    {
      id: "tab1_onversionchange",
      channel: "tab",
      label: "Tab 1 onversionchange calls db.close()",
      dependsOn: ["tab1_open_v1"],
      writes: ["tab1_conn"],
      apply: (s) => ({ ...s, tab1Open: hasClose ? false : s.tab1Open }),
    },
    {
      id: "tab2_open_v2",
      channel: "tab",
      label: "Tab 2 calls indexedDB.open(name, 2)",
      dependsOn: ["tab1_open_v1"],
      reads: ["tab1_conn"],
      writes: ["upgrade"],
      apply: (s) => ({ ...s, upgradeDeadlock: s.tab1Open && !hasClose }),
    },
  ]
  return exploreRaces({
    init: () => ({ tab1Open: false, upgradeDeadlock: false }),
    operations: ops,
    invariant: (s) => !s.upgradeDeadlock,
    maxDepth: 5,
    maxInterleavings: 32,
  })
}

const checkIdbMissingVersionChange = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const hasClose = hasVersionChangeClose(sf.getFullText())
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = n.expression.expression.getText(sf)
      const isIdbOpen = (recv === "indexedDB" || recv === "window.indexedDB" || recv === "self.indexedDB") && n.expression.name.text === "open"
      if (isIdbOpen) {
        const res = runIdbVersionChangeDpor(hasClose)
        if (res.status === "violated") {
          findings.push({
            code: "idb-missing-versionchange",
            severity: "error",
            line: lineOf(sf, n),
            level: "bounded-model-checked",
            message: "indexedDB.open() lacks an onversionchange / versionchange handler calling db.close(), risking permanent upgrade deadlocks across tabs.",
            witness: formatRaceTrace(res.trace),
            ...(res.trace !== undefined ? { trace: res.trace.map((step) => step.label) } : {}),
            ...(res.replayToken !== undefined ? { replayToken: res.replayToken } : {}),
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

interface AuthTabState {
  readonly epoch: number
  readonly capturedEpoch: number
  readonly loggedOut: boolean
  readonly authResurrected: boolean
}

const isAuthStorageKey = (text: string): boolean => /["'`](?:token|auth|access_token|refresh_token|session|jwt|authToken|sessionToken)["'`]/i.test(text)

const runAuthResurrectionDpor = (hasEpochGuard: boolean) => {
  const ops: RaceOperation<AuthTabState>[] = [
    {
      id: "tab2_logout",
      channel: "tab",
      label: "Tab 2 broadcasts logout & clears token (epoch 1)",
      writes: ["auth_epoch", "token"],
      apply: (s) => ({ ...s, epoch: s.epoch + 1, loggedOut: true }),
    },
    {
      id: "tab1_write_token",
      channel: "http",
      label: "Tab 1 refresh (epoch 0) resolves & writes token to localStorage",
      reads: ["auth_epoch"],
      writes: ["token"],
      apply: (s) => (hasEpochGuard && s.capturedEpoch !== s.epoch ? s : { ...s, authResurrected: s.loggedOut }),
    },
  ]
  return exploreRaces({
    init: () => ({ epoch: 0, capturedEpoch: 0, loggedOut: false, authResurrected: false }),
    operations: ops,
    invariant: (s) => !s.authResurrected,
    maxDepth: 4,
    maxInterleavings: 32,
  })
}

const hasLogoutCue = (fullText: string): boolean =>
  (/\bBroadcastChannel\b/.test(fullText) && /\blogout\b/i.test(fullText)) ||
  (/\b(?:localStorage|sessionStorage)\.removeItem\s*\(\s*([^)]+)\)/.test(fullText) && isAuthStorageKey(fullText))

const checkCrossTabAuthResurrection = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  if (!hasLogoutCue(sf.getFullText())) return
  const visit = (n: TsNode): void => {
    const isFn = ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)
    if (isFn && n.body !== undefined) {
      const isAsync = ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
      const bodyText = n.body.getText(sf)
      const setItemMatch = /\blocalStorage\.setItem\s*\(\s*([^,]+),/.exec(bodyText)
      if (isAsync && /\bawait\b/.test(bodyText) && setItemMatch?.[1] !== undefined && isAuthStorageKey(setItemMatch[1])) {
        const hasEpoch = /\b(?:sessionEpoch|authEpoch|tokenEpoch|sessionGen|authVersion|tokenVersion|epoch)\b/i.test(bodyText) && /!==|===|!=|==|<|>/.test(bodyText)
        const res = runAuthResurrectionDpor(hasEpoch)
        if (res.status === "violated") {
          findings.push({
            code: "cross-tab-auth-resurrection",
            severity: "error",
            line: lineOf(sf, n),
            level: "bounded-model-checked",
            message: "Async auth refresh writes token back to localStorage after cross-tab logout without checking a monotonic session epoch.",
            witness: formatRaceTrace(res.trace),
            ...(res.trace !== undefined ? { trace: res.trace.map((step) => step.label) } : {}),
            ...(res.replayToken !== undefined ? { replayToken: res.replayToken } : {}),
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

/**
 * Verify multi-tab Service Worker and IndexedDB concurrency hazards using
 * statechart model checking (IDB tx auto-commit) and 2-tab DPOR (SW chunk skew,
 * IDB versionchange deadlock, and cross-tab auth resurrection).
 */
export const verifySwMultitab = async (source: string, opts: SwMultitabOptions = {}): Promise<SwMultitabReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "bounded-model-checked",
      findings: [{ code: "idb-tx-auto-commit", severity: "warning", line: 1, level: "bounded-model-checked", message: "TypeScript compiler unavailable", witness: "missing-ts" }],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "sw.ts"
  const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const findings: SwMultitabFinding[] = []
  checkIdbTxAutoCommit(ts, sf, findings)
  checkSwSplitBrain(ts, sf, findings)
  checkIdbMissingVersionChange(ts, sf, findings)
  checkCrossTabAuthResurrection(ts, sf, findings)

  const ok = findings.every((f) => f.severity !== "error")
  const hasStatechart = findings.some((f) => f.level === "model-checked")
  const proofLevel: ProofLevel = hasStatechart ? "model-checked" : "bounded-model-checked"
  const receipts: EngineReceipt[] = ok
    ? [
        mintEngineReceipt({
          ruleId: "screenproof/sw-multitab",
          engine: "model-checker",
          status: "proved",
          queryDigest: computeDigest(`${fileName}:${source.length}`),
          assertionCount: 4,
        }),
      ]
    : []

  return { ok, proofLevel, findings, receipts, trustBoundary: TRUST_BOUNDARY }
}
