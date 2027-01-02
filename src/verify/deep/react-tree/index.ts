// Barrel entrypoint composing all inter-component React tree & concurrent rendering deep verifiers.
import { isSelected } from "../../../kernel/analysis"
import { createAstCache, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import { createVcCache, type VcCache } from "../../cache"
import type { EngineReceipt, ProofLevel, ReceiptClaim, TrustBoundaryItem } from "../../../receipt"
import { mergeChecks, weakestLevel } from "../../react/evidence"
import type { ReactRuleCheck } from "../../react/types"
import { verifyBailoutContracts } from "./bailout-contracts"
import { verifyCommitOrder } from "./commit-order"
import { verifyConcurrent } from "./concurrent"
import { verifyIdentityLeak } from "./identity-leak"
import { verifyPingPong } from "./ping-pong"
import { verifyReconcileHydration } from "./reconcile-hydration"
import { verifyRefsLifecycle } from "./refs-lifecycle"
import { verifySyncStore } from "./store-runtime"
import { verifyTransitionsSuspense } from "./transitions-suspense"

/** Source unit accepted by all deep React-tree verifiers (accepts optional cached AST). */
export interface ReactTreeSourceFile {
  readonly path: string
  readonly code: string
  readonly imports?: ReadonlyMap<string, string>
  readonly sourceFile?: import("../../../lang/ts").SourceFile
}

/** Shared options for deep React-tree verification passes. */
export interface ReactTreeDeepOptions {
  /** Select entry graphs that can reach these files. Dependencies stay available. */
  readonly onlyFiles?: ReadonlySet<string>
  /** Qualified rule ids or plugin groups. Keep the full component graph for every selected check. */
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly z3Path?: string
  readonly timeoutMs?: number
  /** Shared state-cell bound per root within one verifier. */
  readonly maxStateCells?: number
  /** Optional distinct-state limit on settled host-event searches. An
   * unfinished frontier gives an inconclusive result, never a proof. */
  readonly maxEventStates?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
  /** Supply the renderer contract when components are exported as library entries. */
  readonly renderEnvironment?: "server" | "client" | "both"
  /** Optional split selector allowing worker shards to run React-tree groups in parallel. */
  readonly reactTreeGroup?: "a" | "b"
}

/** Fast AST node name lookup avoiding `getText(sf)` trivia scanning for identifiers and property chains. */
export const fastCalleeName = (ts: typeof import("../../../lang/ts"), expr: import("../../../lang/ts").Expression): string => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr)) {
    const base = ts.isIdentifier(expr.expression) ? expr.expression.text : fastCalleeName(ts, expr.expression)
    return base ? `${base}.${expr.name.text}` : ""
  }
  return ""
}

/** Fast AST node text lookup using `.text` for identifiers before falling back to `getText(sf)`. */
export const fastNodeText = (ts: typeof import("../../../lang/ts"), sf: import("../../../lang/ts").SourceFile, node: import("../../../lang/ts").Node): string => {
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
  readonly checked?: readonly ReactRuleCheck[]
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
  readonly checked: readonly ReactRuleCheck[]
}

const REACT_TREE_DEEP_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Supplied React entry points, external packages, and dynamic children",
    reason:
      "The source model composes resolved JSX, React APIs, and modeled store operations. Renderer calls supply the root props for their module graphs. Independent exported components are open entries.",
    mitigation: "Supply the renderer entry and dependencies, and use runtime checks for opaque subtrees.",
  },
  {
    surface: "React scheduler, renderer, and environment models",
    reason: "The proof check uses selected commit, cleanup, async and retry schedules. List movement and the initial server/client environment pairs use stated bounds.",
    mitigation: "Use application runtime evidence for scheduler priorities, browser timing, or behavior outside the modeled paths.",
  },
]

/**
 * Run all 9 deep React tree, concurrent rendering, and React 19 contract verifiers:
 * ping-pong termination, post-order fiber commit order, identity-change stale state 2-safety,
 * concurrent tearing / optimistic rollback / `use(promise)` livelock, external store coherence,
 * bailout/memo/context/strict-mode contracts, refs lifecycle, transitions/suspense/error-boundary,
 * and reconciliation/hydration/Activity/Flight/flushSync contracts.
 */
const resolveAstCache = (opts: ReactTreeDeepOptions, ts: typeof import("../../../lang/ts") | undefined): SharedAstCache | undefined =>
  opts.astCache ?? (ts !== undefined ? createAstCache(ts) : undefined)

const withSharedOpts = (opts: ReactTreeDeepOptions, astCache: SharedAstCache | undefined): ReactTreeDeepOptions => ({
  ...opts,
  cache: opts.cache ?? createVcCache(),
  ...(astCache !== undefined ? { astCache } : {}),
})

const abortedReport = (): ReactTreeDeepReport => ({
  ok: true,
  proofLevel: "unverified",
  findings: [],
  proved: [],
  receipts: [],
  checked: [],
  trustBoundary: REACT_TREE_DEEP_TRUST_BOUNDARY,
})

const reportLevelOf = (checked: readonly ReactRuleCheck[]): ProofLevel =>
  checked.length === 0 ? "unverified" : checked.slice(1).reduce((level, item) => weakestLevel(level, item.level), checked[0]!.level)

const groupA = [verifyPingPong, verifyCommitOrder, verifyConcurrent]
const groupB = [verifyIdentityLeak, verifySyncStore, verifyBailoutContracts, verifyRefsLifecycle, verifyTransitionsSuspense, verifyReconcileHydration]

export const verifyReactTreeDeep = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeDeepReport> => {
  if (opts.signal?.aborted) return abortedReport()
  const ts = opts.astCache === undefined ? await loadTypeScript() : undefined
  const sharedOpts = withSharedOpts(opts, resolveAstCache(opts, ts))
  const checks = opts.reactTreeGroup === "a" ? groupA : opts.reactTreeGroup === "b" ? groupB : [...groupA, ...groupB]
  const results = await Promise.all(checks.map(async (check) => check(files, sharedOpts)))
  const selected = (id: string) => !opts.enabledRuleIds || isSelected(id, opts.enabledRuleIds)
  const findings = results.flatMap((r) => r.findings).filter((f) => selected("deep/react/" + f.code))
  const proved = results.flatMap((r) => r.proved).filter((p) => p.ruleId !== undefined && selected(p.ruleId))
  const receipts = results.flatMap((r) => r.receipts)
  const checked = mergeChecks(results.map((r) => r.checked ?? [])).filter((c) => selected(c.ruleId))
  return {
    ok: !findings.some((f) => f.severity === "error"),
    proofLevel: reportLevelOf(checked),
    findings,
    proved,
    receipts,
    checked,
    trustBoundary: REACT_TREE_DEEP_TRUST_BOUNDARY,
  }
}
