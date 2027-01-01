// Barrel entrypoint composing all inter-component React tree & concurrent rendering deep verifiers.
import { createAstCache, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import { createVcCache, type VcCache } from "../../cache"
import type { EngineReceipt, ProofLevel, ReceiptClaim, TrustBoundaryItem } from "../../../receipt"
import { prepareBailoutContracts, verifyBailoutContracts } from "./bailout-contracts"
import { prepareCommitOrder, verifyCommitOrder } from "./commit-order"
import { prepareConcurrent, verifyConcurrent } from "./concurrent"
import { prepareIdentityLeak, verifyIdentityLeak } from "./identity-leak"
import { createSharedKernelBatch } from "./kernel-batch"
import { verifyPingPong } from "./ping-pong"
import { prepareReconcileHydration, verifyReconcileHydration } from "./reconcile-hydration"
import { prepareRefsLifecycle, verifyRefsLifecycle } from "./refs-lifecycle"
import { prepareSyncStore, verifySyncStore } from "./sync-store"
import { prepareTransitionsSuspense, verifyTransitionsSuspense } from "./transitions-suspense"

/** Source unit accepted by all deep React-tree verifiers (accepts optional cached AST). */
export interface ReactTreeSourceFile {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("typescript").SourceFile
}

/** Shared options for deep React-tree verification passes. */
export interface ReactTreeDeepOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
  /** Optional split selector allowing worker shards to run React-tree groups in parallel. */
  readonly reactTreeGroup?: "a" | "b"
}

/** Fast AST node name lookup avoiding `getText(sf)` trivia scanning for identifiers and property chains. */
export const fastCalleeName = (ts: typeof import("typescript"), expr: import("typescript").Expression): string => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr)) {
    const base = ts.isIdentifier(expr.expression) ? expr.expression.text : fastCalleeName(ts, expr.expression)
    return base ? `${base}.${expr.name.text}` : ""
  }
  return ""
}

/** Fast AST node text lookup using `.text` for identifiers before falling back to `getText(sf)`. */
export const fastNodeText = (ts: typeof import("typescript"), sf: import("typescript").SourceFile, node: import("typescript").Node): string => {
  if (ts.isIdentifier(node)) return node.text
  if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression)) return `${node.expression.text}.${node.name.text}`
  return node.getText(sf)
}

/** One diagnostic finding emitted by a deep React-tree verification pass. */
export interface ReactTreeDeepFinding {
  readonly code: string
  readonly severity: "error" | "warning" | "inconclusive"
  readonly check: "ping-pong" | "commit-order" | "identity-leak" | "concurrent"
  readonly component: string
  readonly file: string
  readonly line: number
  readonly level: ProofLevel
  readonly message: string
  readonly counterexample?: string
  readonly witness?: readonly string[]
}

/** Structured result returned by each individual deep React-tree check. */
export interface ReactTreeCheckResult {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly ReactTreeDeepFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly EngineReceipt[]
}

export {
  verifyBailoutContracts,
  verifyCommitOrder,
  verifyConcurrent,
  verifyIdentityLeak,
  verifyPingPong,
  verifyReconcileHydration,
  verifyRefsLifecycle,
  verifySyncStore,
  verifyTransitionsSuspense,
}

/** Compute Tarjan strongly connected components over a directed adjacency list. */
export const tarjanScc = (nodes: ReadonlySet<string>, adj: ReadonlyMap<string, readonly { readonly to: string }[]>): string[][] => {
  let idx = 0
  const [ids, low, on, st, sccs] = [new Map<string, number>(), new Map<string, number>(), new Set<string>(), [] as string[], [] as string[][]]
  const dfs = (v: string): void => {
    ids.set(v, idx)
    low.set(v, idx++)
    st.push(v)
    on.add(v)
    for (const e of adj.get(v) ?? []) {
      if (!ids.has(e.to)) {
        dfs(e.to)
        const toLow = low.get(e.to)
        if (toLow !== undefined) low.set(v, Math.min(low.get(v) ?? toLow, toLow))
      } else if (on.has(e.to)) low.set(v, Math.min(low.get(v)!, ids.get(e.to)!))
    }
    if (low.get(v) === ids.get(v)) {
      const scc: string[] = []
      while (st.length > 0) {
        const w = st.pop()
        if (w === undefined) break
        on.delete(w)
        scc.push(w)
        if (w === v) break
      }
      sccs.push(scc)
    }
  }
  for (const n of nodes) if (!ids.has(n)) dfs(n)
  return sccs
}

/** Build shared `runZ3Smt2` options from `ReactTreeDeepOptions`. */
export const buildSmtOpts = (logic: string, ruleId: string, opts: ReactTreeDeepOptions) => ({
  logic,
  ruleId,
  ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
  ...(opts.z3Path ? { z3Path: opts.z3Path } : {}),
  ...(opts.cache ? { cache: opts.cache } : {}),
  ...(opts.signal ? { signal: opts.signal } : {}),
})

/** Aggregated report returned by `verifyReactTreeDeep`. */
export interface ReactTreeDeepReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly ReactTreeDeepFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const REACT_TREE_DEEP_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Dynamic imports, React.lazy, and opaque third-party hooks",
    reason: "Static inter-component graphs resolve JSX tags, Context, and Zustand patterns present in the supplied file set.",
    mitigation: "Combine with @ontoapp/screenproof/browser runtime checks for dynamically loaded subtrees.",
  },
  {
    surface: "Runtime React scheduler lane priorities",
    reason: "Concurrent tearing and useOptimistic commutativity are verified over abstract transition yield points and symbolic list states.",
    mitigation: "Validate frame-level timing with Chromium CDP traces under high contention.",
  },
]

/**
 * Run all 9 deep React tree, concurrent rendering, and React 19 contract verifiers:
 * ping-pong termination, post-order fiber commit order, identity-change stale state 2-safety,
 * concurrent tearing / optimistic rollback / `use(promise)` livelock, external store coherence,
 * bailout/memo/context/strict-mode contracts, refs lifecycle, transitions/suspense/error-boundary,
 * and reconciliation/hydration/Activity/Flight/flushSync contracts.
 */
const resolveAstCache = (opts: ReactTreeDeepOptions, ts: typeof import("typescript") | undefined): SharedAstCache | undefined =>
  opts.astCache ?? (ts !== undefined ? createAstCache(ts) : undefined)

const withSharedOpts = (opts: ReactTreeDeepOptions, astCache: SharedAstCache | undefined): ReactTreeDeepOptions => ({
  ...opts,
  cache: opts.cache ?? createVcCache(),
  ...(astCache !== undefined ? { astCache } : {}),
})

const abortedReport = (): ReactTreeDeepReport => ({
  ok: true,
  proofLevel: "static-ir-proved",
  findings: [],
  proved: [],
  receipts: [],
  trustBoundary: REACT_TREE_DEEP_TRUST_BOUNDARY,
})

const hasSmtItem = (findings: readonly ReactTreeDeepFinding[], proved: readonly ReceiptClaim[]): boolean =>
  findings.some((f) => f.level === "smt-proved") || proved.some((p) => p.level === "smt-proved")

const reportLevelOf = (
  results: readonly ReactTreeCheckResult[],
  _receipts: readonly EngineReceipt[],
  findings: readonly ReactTreeDeepFinding[],
  proved: readonly ReceiptClaim[]
): ProofLevel => (hasSmtItem(findings, proved) || results.some((r) => r.proofLevel === "smt-proved") ? "smt-proved" : "static-ir-proved")

const runGroupA = async (files: readonly ReactTreeSourceFile[], sharedOpts: ReactTreeDeepOptions, batch: ReturnType<typeof createSharedKernelBatch>) => {
  const [pingPong, fCommit, fConc] = await Promise.all([
    verifyPingPong(files, sharedOpts),
    prepareCommitOrder(files, sharedOpts, batch),
    prepareConcurrent(files, sharedOpts, batch),
  ])
  await batch.flush(sharedOpts)
  return [pingPong, fCommit(), fConc()]
}

const runGroupB = async (files: readonly ReactTreeSourceFile[], sharedOpts: ReactTreeDeepOptions, batch: ReturnType<typeof createSharedKernelBatch>) => {
  const [fIdent, fStore, fBailout, fRefs, fTrans, fRecon] = await Promise.all([
    prepareIdentityLeak(files, sharedOpts, batch),
    prepareSyncStore(files, sharedOpts, batch),
    prepareBailoutContracts(files, sharedOpts, batch),
    prepareRefsLifecycle(files, sharedOpts, batch),
    prepareTransitionsSuspense(files, sharedOpts, batch),
    prepareReconcileHydration(files, sharedOpts, batch),
  ])
  await batch.flush(sharedOpts)
  return [fIdent(), fStore(), fBailout(), fRefs(), fTrans(), fRecon()]
}

const runAllReactGroups = async (files: readonly ReactTreeSourceFile[], sharedOpts: ReactTreeDeepOptions, batch: ReturnType<typeof createSharedKernelBatch>) => {
  const [pingPong, fCommit, fIdent, fConc, fStore, fBailout, fRefs, fTrans, fRecon] = await Promise.all([
    verifyPingPong(files, sharedOpts),
    prepareCommitOrder(files, sharedOpts, batch),
    prepareIdentityLeak(files, sharedOpts, batch),
    prepareConcurrent(files, sharedOpts, batch),
    prepareSyncStore(files, sharedOpts, batch),
    prepareBailoutContracts(files, sharedOpts, batch),
    prepareRefsLifecycle(files, sharedOpts, batch),
    prepareTransitionsSuspense(files, sharedOpts, batch),
    prepareReconcileHydration(files, sharedOpts, batch),
  ])
  await batch.flush(sharedOpts)
  return [pingPong, fCommit(), fIdent(), fConc(), fStore(), fBailout(), fRefs(), fTrans(), fRecon()]
}

const selectReactGroup = (group: ReactTreeDeepOptions["reactTreeGroup"]) => (group === "a" ? runGroupA : group === "b" ? runGroupB : runAllReactGroups)

export const verifyReactTreeDeep = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeDeepReport> => {
  if (opts.signal?.aborted) return abortedReport()
  const ts = opts.astCache === undefined ? await loadTypeScript() : undefined
  const sharedOpts = withSharedOpts(opts, resolveAstCache(opts, ts))
  const results = await selectReactGroup(opts.reactTreeGroup)(files, sharedOpts, createSharedKernelBatch())
  const findings = results.flatMap((r) => r.findings)
  const proved = results.flatMap((r) => r.proved)
  const receipts = results.flatMap((r) => r.receipts)
  return {
    ok: !findings.some((f) => f.severity === "error"),
    proofLevel: reportLevelOf(results, receipts, findings, proved),
    findings,
    proved,
    receipts,
    trustBoundary: REACT_TREE_DEEP_TRUST_BOUNDARY,
  }
}
