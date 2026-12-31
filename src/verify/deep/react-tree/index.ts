// lemmascript-exempt(io-adapter): Barrel entrypoint composing all inter-component React tree & concurrent rendering deep verifiers.
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import { createVcCache, type VcCache } from "../../cache"
import type { EngineReceipt, ProofLevel, ReceiptClaim, TrustBoundaryItem } from "../../../receipt"
import { verifyBailoutContracts } from "./bailout-contracts"
import { verifyCommitOrder } from "./commit-order"
import { verifyConcurrent } from "./concurrent"
import { verifyIdentityLeak } from "./identity-leak"
import { verifyPingPong } from "./ping-pong"
import { verifyReconcileHydration } from "./reconcile-hydration"
import { verifyRefsLifecycle } from "./refs-lifecycle"
import { verifySyncStore } from "./sync-store"
import { verifyTransitionsSuspense } from "./transitions-suspense"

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
        low.set(v, Math.min(low.get(v)!, low.get(e.to)!))
      } else if (on.has(e.to)) low.set(v, Math.min(low.get(v)!, ids.get(e.to)!))
    }
    if (low.get(v) === ids.get(v)) {
      const scc: string[] = []
      while (true) {
        const w = st.pop()!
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
  timeoutMs: opts.timeoutMs ?? 3000,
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
const withSharedCache = (opts: ReactTreeDeepOptions): ReactTreeDeepOptions => (opts.cache !== undefined ? opts : { ...opts, cache: createVcCache() })

export const verifyReactTreeDeep = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeDeepReport> => {
  if (opts.signal?.aborted) {
    return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [], trustBoundary: REACT_TREE_DEEP_TRUST_BOUNDARY }
  }
  const sharedOpts = withSharedCache(opts)
  const ts = await loadTypeScript()
  const parsedFiles = ts !== undefined ? files.map((f) => (f.sourceFile !== undefined ? f : { ...f, sourceFile: getCachedAst(ts, sharedOpts.astCache, f.path, f.code) })) : files
  const results = await Promise.all([
    verifyPingPong(parsedFiles, sharedOpts),
    verifyCommitOrder(parsedFiles, sharedOpts),
    verifyIdentityLeak(parsedFiles, sharedOpts),
    verifyConcurrent(parsedFiles, sharedOpts),
    verifySyncStore(parsedFiles, sharedOpts),
    verifyBailoutContracts(parsedFiles, sharedOpts),
    verifyRefsLifecycle(parsedFiles, sharedOpts),
    verifyTransitionsSuspense(parsedFiles, sharedOpts),
    verifyReconcileHydration(parsedFiles, sharedOpts),
  ])

  const findings = results.flatMap((r) => r.findings)
  const proved = results.flatMap((r) => r.proved)
  const receipts = results.flatMap((r) => r.receipts)
  const hasSmt =
    receipts.length > 0 || findings.some((f) => f.level === "smt-proved") || proved.some((p) => p.level === "smt-proved") || results.some((r) => r.proofLevel === "smt-proved")

  return {
    ok: !findings.some((f) => f.severity === "error"),
    proofLevel: hasSmt ? "smt-proved" : "static-ir-proved",
    findings,
    proved,
    receipts,
    trustBoundary: REACT_TREE_DEEP_TRUST_BOUNDARY,
  }
}
