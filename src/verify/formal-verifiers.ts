// Compatibility entrypoint. The CLI, worker and public SDK share these implementations.
import { runAnalyses, mergeAnalyses } from "../kernel/analysis"
import { FORMAL_PLUGINS } from "../standard/formal"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { type SharedAstCache } from "./ast-utils"
import type { VcCache } from "./cache"

export interface FormalAuditResult {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  /** Rule IDs covered by a real formal verifier so callers can suppress redundant regex fallbacks. */
  readonly coveredRuleIds: ReadonlySet<string>
}

export interface FormalAuditOptions {
  readonly project: ProjectSnapshot
  readonly enabledRuleIds: ReadonlySet<string>
  readonly cache?: VcCache
  readonly skipSmt?: boolean
  /** Skip only Bayleaf UI machine proving (step 11) while keeping SMT checks in other verifiers active. */
  readonly skipProve?: boolean
  readonly timeoutMs?: number
  readonly seeds?: readonly number[]
  readonly checkMutations?: boolean
  readonly allowedOrigins?: readonly string[]
  readonly signal?: AbortSignal
  /** Optional relative-file filter (e.g. from `--since <ref>`) restricting per-file reports while keeping full module graph. */
  readonly onlyFiles?: ReadonlySet<string>
  /** Optional shared AST cache across formal, auto-extract, and deep auditors. */
  readonly astCache?: SharedAstCache
  /** Restrict execution to `"per-file"` or `"global"` passes for multi-core sharding (default `"all"`). */
  readonly options?: ReadonlyMap<string, Readonly<Record<string, unknown>>>
  readonly passMode?: "all" | "per-file" | "global"
}

export const runFormalVerifiers = async (opts: FormalAuditOptions): Promise<FormalAuditResult> => {
  const rules = FORMAL_PLUGINS.flatMap((p) => p.rules)
  const input = { ...opts, astCache: opts.astCache ?? new Map<string, import("typescript").SourceFile>() }
  const results: FormalAuditResult[] = []
  if (opts.passMode !== "global") results.push(await runAnalyses(rules, input, "source"))
  if (opts.passMode !== "per-file") results.push(await runAnalyses(rules, input, "project"))
  return mergeAnalyses(results)
}
