// lemmascript-exempt(io-adapter): Barrel runner for the deep async races, query/cache coherency, event-loop, and multi-tab SW/IDB verification suite.
import type { EngineReceipt, ProofLevel, ReceiptClaim, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { verifyEventLoop, type EventLoopFinding, type EventLoopFindingCode, type EventLoopOptions, type EventLoopReport } from "./event-loop"
import { verifyPromiseGraph, type PromiseGraphFinding, type PromiseGraphFindingCode, type PromiseGraphOptions, type PromiseGraphReport } from "./promise-graph"
import {
  verifyQueryCache,
  type CacheKeySegment,
  type CacheOpSite,
  type MutationSite,
  type QueryCacheFinding,
  type QueryCacheFindingCode,
  type QueryCacheOptions,
  type QueryCacheReport,
  type QueryKeySite,
} from "./query-cache"
import { verifySwMultitab, type SwMultitabFinding, type SwMultitabFindingCode, type SwMultitabOptions, type SwMultitabReport } from "./sw-multitab"

export {
  verifyEventLoop,
  verifyPromiseGraph,
  verifyQueryCache,
  verifySwMultitab,
  type CacheKeySegment,
  type CacheOpSite,
  type EventLoopFinding,
  type EventLoopFindingCode,
  type EventLoopOptions,
  type EventLoopReport,
  type MutationSite,
  type PromiseGraphFinding,
  type PromiseGraphFindingCode,
  type PromiseGraphOptions,
  type PromiseGraphReport,
  type QueryCacheFinding,
  type QueryCacheFindingCode,
  type QueryCacheOptions,
  type QueryCacheReport,
  type QueryKeySite,
  type SwMultitabFinding,
  type SwMultitabFindingCode,
  type SwMultitabOptions,
  type SwMultitabReport,
}

export type DeepConcurrencyFinding = QueryCacheFinding | EventLoopFinding | PromiseGraphFinding | SwMultitabFinding

export interface DeepConcurrencyOptions {
  readonly fileName?: string
  readonly sourceFile?: import("typescript").SourceFile
  readonly astCache?: SharedAstCache
  readonly useSmt?: boolean
  readonly smtTimeoutMs?: number
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly usesShadowDom?: boolean
}

export interface DeepConcurrencyReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly DeepConcurrencyFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly reports: {
    readonly queryCache: QueryCacheReport
    readonly eventLoop: EventLoopReport
    readonly promiseGraph: PromiseGraphReport
    readonly swMultitab: SwMultitabReport
  }
}

const highestProofLevel = (reports: readonly { readonly proofLevel: ProofLevel }[]): ProofLevel => {
  const rank = (level: ProofLevel): number => {
    if (level === "smt-proved") return 4
    if (level === "model-checked") return 3
    if (level === "bounded-model-checked") return 2
    return 1
  }
  let best: ProofLevel = "static-ir-proved"
  for (const r of reports) {
    if (rank(r.proofLevel) > rank(best)) best = r.proofLevel
  }
  return best
}

/**
 * Run all 4 deep concurrency verification suites on a single parsed TS/TSX AST:
 * query/cache coherency, browser event-loop races, inter-procedural promise graph,
 * and multi-tab Service Worker / IndexedDB concurrency.
 */
export const verifyConcurrencyDeep = async (source: string, opts: DeepConcurrencyOptions = {}): Promise<DeepConcurrencyReport> => {
  const ts = await loadTypeScript()
  const fileName = opts.fileName ?? "module.tsx"
  const sf = opts.sourceFile ?? (ts !== undefined ? getCachedAst(ts, opts.astCache, fileName, source) : undefined)

  const [queryCache, eventLoop, promiseGraph, swMultitab] = await Promise.all([
    verifyQueryCache(source, {
      fileName,
      ...(sf !== undefined ? { sourceFile: sf } : {}),
      ...(opts.useSmt !== undefined ? { useSmt: opts.useSmt } : {}),
      ...(opts.smtTimeoutMs !== undefined ? { smtTimeoutMs: opts.smtTimeoutMs } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    }),
    verifyEventLoop(source, { fileName, ...(sf !== undefined ? { sourceFile: sf } : {}), ...(opts.usesShadowDom !== undefined ? { usesShadowDom: opts.usesShadowDom } : {}) }),
    verifyPromiseGraph(source, { fileName, ...(sf !== undefined ? { sourceFile: sf } : {}) }),
    verifySwMultitab(source, { fileName, ...(sf !== undefined ? { sourceFile: sf } : {}) }),
  ])

  const findings: DeepConcurrencyFinding[] = [...queryCache.findings, ...eventLoop.findings, ...promiseGraph.findings, ...swMultitab.findings]
  const receipts: EngineReceipt[] = [...queryCache.receipts, ...eventLoop.receipts, ...promiseGraph.receipts, ...swMultitab.receipts]
  const trustBoundary: TrustBoundaryItem[] = [...queryCache.trustBoundary, ...eventLoop.trustBoundary, ...promiseGraph.trustBoundary, ...swMultitab.trustBoundary]

  const proved: ReceiptClaim[] = []
  const hasQueryCue =
    /\b(?:useQuery|useInfiniteQuery|useSuspenseQuery|useMutation|useSWR|useSWRImmutable|cancelQueries|invalidateQueries|removeQueries|resetQueries|mutate)\b/.test(source)
  const hasEventCue = /\b(?:onBlur|onClick|createPortal|attachShadow|customElements|onChange|useSearchParams)\b/.test(source)
  const hasPromiseCue = /\b(?:async|await|fetch|AbortController|Promise)\b/.test(source)
  const hasSwCue = /\b(?:indexedDB|skipWaiting|clients\.claim|caches\.|BroadcastChannel|storage)\b/.test(source)
  if (queryCache.ok && hasQueryCue) {
    proved.push({
      subject: fileName,
      property: "query/cache prefix coverage and optimistic rollback linearizability",
      level: queryCache.proofLevel,
      detail: queryCache.proofLevel === "bounded-model-checked" ? "DPOR checked" : "static key-prefix check passed",
    })
  }
  if (eventLoop.ok && hasEventCue) {
    proved.push({
      subject: fileName,
      property: "browser event-loop, portal, Shadow DOM, IME, and history sync safety",
      level: eventLoop.proofLevel,
      detail: eventLoop.checkedModels > 0 ? `statechart model-checked (${eventLoop.checkedModels} model(s))` : "6 event-loop statechart rules passed",
    })
  }
  if (promiseGraph.ok && hasPromiseCue) {
    proved.push({
      subject: fileName,
      property: "inter-procedural promise graph and AbortSignal typestate safety",
      level: promiseGraph.proofLevel,
      detail: promiseGraph.exploredInterleavings > 0 ? `2-invocation DPOR checked (${promiseGraph.exploredInterleavings} interleaving(s))` : "4 async-handler DPOR rules passed",
    })
  }
  if (swMultitab.ok && hasSwCue) {
    proved.push({
      subject: fileName,
      property: "multi-tab Service Worker and IndexedDB concurrency safety",
      level: swMultitab.proofLevel,
      detail: "SW/IDB 2-tab DPOR & statechart rules passed",
    })
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: highestProofLevel([queryCache, eventLoop, promiseGraph, swMultitab]),
    findings,
    proved,
    receipts,
    trustBoundary,
    reports: { queryCache, eventLoop, promiseGraph, swMultitab },
  }
}
