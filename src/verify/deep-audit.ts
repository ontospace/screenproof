import { runAnalyses } from "../kernel/analysis"
import { DEEP_PLUGINS } from "../standard/deep"
import { frameworkAnalyses } from "../standard/frameworks"
import type { SharedAstCache } from "./ast-utils"
import type { ProjectSnapshot } from "../kernel/types"
import type { VcCache } from "./cache"
import type { FormalAuditResult } from "./formal-verifiers"
export interface DeepAuditOptions {
  readonly project: ProjectSnapshot
  readonly allProjectPaths?: readonly string[]
  readonly skipSmt?: boolean
  readonly onlyFiles?: ReadonlySet<string>
  readonly timeoutMs?: number
  readonly astCache?: SharedAstCache
  /** Optional enabled rule IDs allowing callers to disable slow `deep/*` suites or checks. */
  readonly options?: NonNullable<import("../kernel/analysis").AnalysisInput["options"]>
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly concurrency?: number
  readonly reactTreeGroup?: "a" | "b"
}

export const runDeepAudit = async (opts: DeepAuditOptions): Promise<FormalAuditResult> =>
  runAnalyses(
    [...DEEP_PLUGINS, ...frameworkAnalyses("deep")].flatMap((p) => p.rules),
    {
      ...opts,
      astCache: opts.astCache ?? new Map<string, import("typescript").SourceFile>(),
      enabledRuleIds: opts.enabledRuleIds ?? new Set(["*"]),
    },
    "deep"
  )
