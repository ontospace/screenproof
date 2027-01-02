// Compatibility entrypoint. The CLI, worker and public SDK share these implementations.
import { isSelected, runAnalyses, mergeAnalyses } from "../kernel/analysis"
import { ruleApplies } from "../kernel/project-sources"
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
  readonly allProjectPaths?: readonly string[]
  readonly capHit?: "max-files" | "max-duration"
  /** Restrict execution to `"per-file"` or `"global"` passes for multi-core sharding (default `"all"`). */
  readonly options?: ReadonlyMap<string, Readonly<Record<string, unknown>>>
  readonly passMode?: "all" | "per-file" | "global"
}

export const runFormalVerifiers = async (opts: FormalAuditOptions): Promise<FormalAuditResult> => {
  const rules = FORMAL_PLUGINS.flatMap((p) => p.rules)
  const input = { ...opts, astCache: opts.astCache ?? new Map<string, import("../lang/ts").SourceFile>() }
  const results: FormalAuditResult[] = []
  if (opts.passMode !== "global") results.push(await runAnalyses(rules, input, "source"))
  if (opts.passMode !== "per-file") {
    if (opts.signal?.aborted) {
      const findings: ReceiptFinding[] = rules
        .filter((r) => r.analysis?.phase === "project" && isSelected(r.id, opts.enabledRuleIds) && ruleApplies(r, opts.project))
        .map((r) => ({
          code: r.id,
          location: opts.project.rootDir,
          severity: "inconclusive",
          level: "unverified",
          message: "Analysis was cancelled before project verification.",
        }))
      results.push({ findings, proved: [], trustBoundary: [], coveredRuleIds: new Set() })
    } else {
      results.push(await runAnalyses(rules, input, "project"))
    }
  }
  return mergeAnalyses(results)
}
