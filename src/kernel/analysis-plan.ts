import { runAnalyses, emptyAnalysis, type AnalysisInput, type AnalysisReport } from "./analysis"
import { validateRuleOptions, type ResolvedRulePlan } from "./define"
import { ruleApplies } from "./project-sources"
import type { ProjectSnapshot, ScreenproofConfig } from "./types"

/** Schedule grouped analyzers once, including when a config enables a single rule. */
export const runPlannedAnalyses = async (
  plans: readonly ResolvedRulePlan[],
  project: ProjectSnapshot,
  config: ScreenproofConfig,
  runtime: Partial<AnalysisInput>
): Promise<AnalysisReport> => {
  const grouped = plans.filter(
    ({ rule, severity, options }) => rule.analysis && severity !== "off" && ruleApplies(rule, project) && validateRuleOptions(rule.optionsSchema, options).length === 0
  )
  if (grouped.length === 0) return emptyAnalysis()
  const severity = new Map(grouped.map((p) => [p.rule.id, p.severity]))
  const engines = config.engines
  const report = await runAnalyses(
    grouped.map((p) => p.rule),
    {
      ...runtime,
      project,
      enabledRuleIds: new Set(severity.keys()),
      options: new Map(grouped.map((p) => [p.rule.id, p.options])),
      ...(engines?.maxStates !== undefined ? { maxStates: engines.maxStates } : {}),
      ...(engines?.maxZones !== undefined ? { maxZones: engines.maxZones } : {}),
      ...(engines?.smtTimeoutMs !== undefined ? { timeoutMs: engines.smtTimeoutMs } : {}),
      ...(engines?.concurrency !== undefined ? { concurrency: engines.concurrency } : {}),
      ...(config.authFunctions ? { authFunctions: config.authFunctions } : {}),
    }
  )
  return report
}
