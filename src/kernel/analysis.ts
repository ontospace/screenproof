import { recoverAnalysis } from "./analysis-isolation"
import { inheritLanguages, ruleApplies } from "./project-sources"
import type { RuleContext, ProjectSnapshot, ScreenproofPlugin, ScreenproofRule } from "./types"
import { checkAnalysisEvidence, compilerAnalysis, isCompilerAnalysis } from "./analysis-evidence"
import { receiptCursor, scopedClaims, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import type { SharedAstCache } from "../verify/ast-utils"
import type { VcCache } from "../verify/cache"
import type { BayleafBackend } from "../verify/bayleaf"

export type AnalysisPhase = "source" | "project" | "extract" | "deep" | "syntax" | "runtime" | "browser"
export interface AnalysisInput {
  readonly project: ProjectSnapshot
  readonly enabledRuleIds: ReadonlySet<string>
  readonly options?: ReadonlyMap<string, Readonly<Record<string, unknown>>>
  readonly allProjectPaths?: readonly string[]
  readonly onlyFiles?: ReadonlySet<string>
  readonly cache?: VcCache
  readonly astCache?: SharedAstCache
  readonly skipSmt?: boolean
  readonly skipProve?: boolean
  readonly timeoutMs?: number
  readonly seeds?: readonly number[]
  readonly checkMutations?: boolean
  readonly allowedOrigins?: readonly string[]
  readonly signal?: AbortSignal
  readonly concurrency?: number
  readonly maxStates?: number
  readonly maxZones?: number
  readonly bayleafBackend?: BayleafBackend
  readonly authFunctions?: readonly string[]
  readonly reactTreeGroup?: "a" | "b"
  readonly entry?: string
  readonly runs?: number
  readonly seed?: number
  readonly twice?: boolean
  /** Runtime modules and browsers are opt-in, even for the all-rules preset. */
  readonly executeMachines?: boolean
  readonly browser?: import("../standard/crawl-probe").CrawlProbeOptions
  readonly assets?: readonly import("../verify/jsx-audit").BuiltAsset[]
  readonly jsx?: Omit<import("../verify/jsx-audit").JsxAuditOptions, "files" | "readFile" | "astCache">
  readonly capHit?: "max-files" | "max-duration"
}
export interface AnalysisReport {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly coveredRuleIds: ReadonlySet<string>
}
export interface Analysis {
  readonly phase: AnalysisPhase
  readonly run: (ctx: AnalysisInput) => Promise<AnalysisReport>
}
export type AnalysisRule = Omit<ScreenproofRule, "run" | "analysis" | "appliesTo"> & { readonly appliesTo?: ScreenproofRule["appliesTo"] }
export interface AnalysisDefinition extends Analysis, Pick<ScreenproofPlugin, "languages" | "extensions"> {
  readonly name: string
  readonly version: string
  readonly rules: readonly AnalysisRule[]
}

const applicable = (): boolean => true
const fromContext = (ctx: RuleContext, enabledRuleIds: ReadonlySet<string>): AnalysisInput => ({
  project: ctx.project,
  enabledRuleIds,
  maxStates: ctx.engines.maxStates,
  maxZones: ctx.engines.maxZones,
  ...(ctx.signal ? { signal: ctx.signal } : {}),
  ...(ctx.engines.smtTimeoutMs !== undefined ? { timeoutMs: ctx.engines.smtTimeoutMs } : {}),
})

/** Direct single-rule execution uses the same project analysis. */
export const sourceHandler = (analysis: Analysis): Pick<ScreenproofRule, "analysis" | "run"> => ({
  analysis,
  run: async (ctx, options) => {
    const report = await analysis.run({ ...fromContext(ctx, new Set([ctx.ruleId])), options: new Map([[ctx.ruleId, options]]) })
    return report.findings
      .filter((f) => f.code === ctx.ruleId)
      .map((f) => ({
        ruleId: ctx.ruleId,
        location: f.location,
        message: f.message,
        severity: f.severity === "warning" ? ("warn" as const) : f.severity,
        proofLevel: f.level ?? ("unverified" as const),
        ...(f.counterexample ? { counterexample: f.counterexample } : {}),
        ...(f.receipt ? { receipt: f.receipt } : {}),
        ...(f.replayToken ? { replayToken: f.replayToken } : {}),
      }))
  },
})

/** A multi-rule pass can share a project graph, fixed point or kernel batch.
 * The low-level callback owns its lowering and evidence, like a framework
 * adapter. Prefer defineSourceRule for ordinary solver-backed checks. */
export const defineAnalysisPlugin = (definition: AnalysisDefinition): ScreenproofPlugin => {
  const analysis: Analysis = { phase: definition.phase, run: definition.run }
  const rules: ScreenproofRule[] = definition.rules.map((rule) => ({
    ...rule,
    appliesTo: rule.appliesTo ?? applicable,
    ...sourceHandler(analysis),
  }))
  const { name, version, languages, extensions } = definition
  return inheritLanguages({ name, version, rules, ...(languages ? { languages } : {}), ...(extensions ? { extensions } : {}) })
}

/** Internal hosts use the in-tree compiler's domain-specific evidence. */
export const defineCompilerPlugin = (definition: AnalysisDefinition): ScreenproofPlugin => {
  const plugin = defineAnalysisPlugin(definition)
  for (const rule of plugin.rules) if (rule.analysis) compilerAnalysis(rule.analysis)
  return plugin
}
export const emptyAnalysis = (): AnalysisReport => ({ findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set() })
export const mergeAnalyses = (reports: readonly AnalysisReport[]): AnalysisReport => {
  const findings = reports.flatMap((r) => r.findings)
  return {
    findings,
    proved: scopedClaims(
      reports.flatMap((r) => r.proved),
      findings
    ),
    trustBoundary: reports.flatMap((r) => r.trustBoundary),
    coveredRuleIds: new Set(reports.flatMap((r) => [...r.coveredRuleIds])),
  }
}

export const isSelected = (id: string, selection: ReadonlySet<string>): boolean => {
  if (selection.has(id) || selection.has("*")) return true
  for (let i = id.indexOf("/"); i !== -1; i = id.indexOf("/", i + 1)) {
    const key = id.slice(0, i)
    if (selection.has(key) || selection.has(key + "/*")) return true
  }
  return false
}

export const runAnalyses = async (rules: readonly ScreenproofRule[], input: AnalysisInput, phase?: AnalysisPhase): Promise<AnalysisReport> => {
  const groups = new Map<Analysis, Set<string>>()
  for (const rule of rules) {
    const analysis = rule.analysis
    if (!analysis || (phase && analysis.phase !== phase) || !isSelected(rule.id, input.enabledRuleIds) || !ruleApplies(rule, input.project)) continue
    const ids = groups.get(analysis) ?? new Set<string>()
    ids.add(rule.id)
    groups.set(analysis, ids)
  }
  const reports: AnalysisReport[] = []
  // Serial at the plugin boundary. Individual engines can parallelize without
  // keeping several whole-project TypeScript programs resident at once.
  for (const [analysis, enabledRuleIds] of groups) {
    if (input.signal?.aborted) {
      reports.push({
        ...emptyAnalysis(),
        findings: [...enabledRuleIds].map((code) => ({
          code,
          location: input.project.rootDir,
          severity: "inconclusive",
          level: "unverified",
          message: "Analysis cancelled before completion.",
        })),
      })
      break
    }
    let report: AnalysisReport
    try {
      const start = receiptCursor()
      const raw = await analysis.run({ ...input, enabledRuleIds: new Set(enabledRuleIds) })
      report = isCompilerAnalysis(analysis) ? raw : checkAnalysisEvidence(raw, enabledRuleIds, start)
    } catch (error) {
      if (input.signal?.aborted) {
        reports.push({
          ...emptyAnalysis(),
          findings: [...enabledRuleIds].map((code) => ({
            code,
            location: input.project.rootDir,
            severity: "inconclusive",
            level: "unverified",
            message: "Analysis cancelled during verification.",
          })),
        })
        break
      }
      report = mergeAnalyses(await recoverAnalysis(analysis, { ...input, enabledRuleIds }, error, isCompilerAnalysis(analysis)))
    }
    const findings = report.findings.filter((f) => enabledRuleIds.has(f.code))
    const blocked = new Set(findings.map((f) => f.code))
    const proved = report.proved.filter((claim) => {
      const id = claim.ruleId ?? claim.subject
      return enabledRuleIds.has(id) ? !blocked.has(id) || claim.subject !== id : !claim.ruleId && !rules.some((r) => r.id === id)
    })
    const owned = proved.map((claim) =>
      claim.ruleId
        ? claim
        : enabledRuleIds.has(claim.subject)
          ? { ...claim, ruleId: claim.subject }
          : enabledRuleIds.size === 1
            ? { ...claim, ruleId: [...enabledRuleIds][0] }
            : claim
    )
    reports.push({ findings, proved: owned, trustBoundary: report.trustBoundary, coveredRuleIds: new Set([...report.coveredRuleIds].filter((id) => enabledRuleIds.has(id))) })
  }
  return mergeAnalyses(reports)
}
