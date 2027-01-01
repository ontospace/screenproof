import { runAnalyses } from "../kernel/analysis"
import { EXTRACT_PLUGINS } from "../standard/extract"
import { frameworkAnalyses } from "../standard/frameworks"
import type { ProjectSnapshot } from "../kernel/types"
import type { SharedAstCache } from "./ast-utils"
import type { VcCache } from "./cache"
import type { BayleafBackend } from "./bayleaf"
import type { FormalAuditResult } from "./formal-verifiers"

export interface AutoExtractAuditOptions {
  readonly project: ProjectSnapshot
  readonly options?: NonNullable<import("../kernel/analysis").AnalysisInput["options"]>
  readonly enabledRuleIds: ReadonlySet<string>
  readonly skipSmt?: boolean
  readonly skipProve?: boolean
  readonly maxStates?: number
  readonly maxZones?: number
  readonly onlyFiles?: ReadonlySet<string>
  readonly astCache?: SharedAstCache
  readonly cache?: VcCache
  readonly timeoutMs?: number
  readonly signal?: AbortSignal
  readonly bayleafBackend?: BayleafBackend
  readonly authFunctions?: readonly string[]
}

export const runAutoExtractAudit = async (opts: AutoExtractAuditOptions): Promise<FormalAuditResult> =>
  runAnalyses(
    [...EXTRACT_PLUGINS, ...frameworkAnalyses("extract")].flatMap((p) => p.rules),
    { ...opts, astCache: opts.astCache ?? new Map<string, import("../lang/ts").SourceFile>() },
    "extract"
  )
