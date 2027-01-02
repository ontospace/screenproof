// Barrel runner for the deep async races, query/cache coherency, event-loop, and multi-tab SW/IDB verification suite.
import type { EngineReceipt, ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { sourceModel } from "./source"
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
  readonly sourceFile?: import("../../../lang/ts").SourceFile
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
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly reports: {
    readonly queryCache: QueryCacheReport
    readonly eventLoop: EventLoopReport
    readonly promiseGraph: PromiseGraphReport
    readonly swMultitab: SwMultitabReport
  }
}

/** Run all concurrency obligations with one shared TypeScript symbol model. */
export const verifyConcurrencyDeep = async function (source: string, opts: DeepConcurrencyOptions = {}): Promise<DeepConcurrencyReport> {
  const fileName = opts.fileName ?? "module.tsx"
  const ts = await loadTypeScript()
  const text = opts.sourceFile?.text ?? source
  const model = ts ? await sourceModel(ts, fileName, text) : undefined
  const options = { ...opts, fileName }
  const [queryCache, eventLoop, promiseGraph, swMultitab] = await Promise.all([
    verifyQueryCache(text, options, model),
    verifyEventLoop(text, options, model),
    verifyPromiseGraph(text, options, model),
    verifySwMultitab(text, options, model),
  ])
  const reports = [queryCache, eventLoop, promiseGraph, swMultitab] as const
  const findings: DeepConcurrencyFinding[] = reports.flatMap((report) => Array.from<DeepConcurrencyFinding>(report.findings))
  const incomplete = reports.flatMap((report) => report.incomplete)
  const incompleteKeys = new Set(incomplete.map((f) => JSON.stringify([f.location, f.code])))
  const proved = reports.flatMap((report) => report.proved).filter((claim) => !incompleteKeys.has(JSON.stringify([claim.subject, claim.property])))
  const receipts = reports.flatMap((report) => report.receipts)
  const trustBoundary = reports.flatMap((report) => report.trustBoundary)
  const levels = new Set([...proved.map((claim) => claim.level), ...findings.map((finding) => finding.level)])
  const proofLevel =
    incomplete.length > 0 || levels.size === 0
      ? "unverified"
      : levels.size === 1
        ? levels.values().next().value!
        : levels.has("bounded-model-checked")
          ? "bounded-model-checked"
          : "static-ir-proved"
  return {
    ok: reports.every((report) => report.ok),
    proofLevel,
    findings,
    proved,
    incomplete,
    receipts,
    trustBoundary,
    reports: { queryCache, eventLoop, promiseGraph, swMultitab },
  }
}
