// A framework can lower several independent source models. Host both public
// entry points on the same analysis and keep each model's rule selection local.
import { emptyAnalysis, isSelected, mergeAnalyses, type AnalysisInput, type AnalysisReport } from "../kernel/analysis"
import { ruleInfo, runSourceBatch, type LowerSources } from "../kernel/source-batch"
import type { ProjectSnapshot } from "../kernel/types"
import type { RuleCatalogEntry } from "../standard/metadata"
import type { FrameworkVerifyContext, FrameworkKernelSpec, FrameworkPlugin, FrameworkRuleSpec } from "./types"

export interface SourceGroup {
  readonly rules: readonly RuleCatalogEntry[]
  readonly kernels?: readonly FrameworkKernelSpec[]
  readonly run: LowerSources
}

export interface SourceFrameworkDefinition extends Pick<FrameworkPlugin, "id" | "displayName" | "phase" | "extensions" | "languages" | "version"> {
  readonly packages?: readonly string[]
  readonly groups: readonly SourceGroup[]
  readonly cue?: FrameworkPlugin["cue"]
}

const asSpec = (entry: RuleCatalogEntry): FrameworkRuleSpec => {
  if (entry.defaultSeverity === "off") throw new TypeError("A framework rule requires a default severity when enabled: " + entry.id)
  const { defaultSeverity, ...meta } = entry
  return { ...meta, severity: defaultSeverity === "warn" ? "warning" : defaultSeverity, needs: ruleInfo(entry).needs }
}

const snapshot = (ctx: FrameworkVerifyContext): ProjectSnapshot => {
  if (ctx.project) return ctx.project
  const sources = new Map([...ctx.codeFiles, ...ctx.tsxFiles].map((file) => [file.path, file.code]))
  return {
    rootDir: ".",
    files: [...new Set([...ctx.allProjectPaths, ...sources.keys()])],
    readFile: (file) => sources.get(file),
    ...(ctx.mode ? { mode: ctx.mode } : {}),
  }
}

export const defineSourceFramework = ({ groups, packages = [], cue, ...identity }: SourceFrameworkDefinition): FrameworkPlugin => {
  const rules = groups.flatMap((group) => group.rules.map(asSpec))
  const seen = new Set<string>()
  for (const { id } of rules) {
    if (seen.has(id)) throw new Error("Duplicate framework rule " + id)
    seen.add(id)
  }
  const kernels = new Map<string, FrameworkKernelSpec>()
  for (const { kernels: specs } of groups)
    for (const spec of specs ?? []) {
      const prior = kernels.get(spec.id)
      if (prior && (prior.moduleName !== spec.moduleName || prior.specPath !== spec.specPath)) throw new Error("Conflicting kernel definitions for " + spec.id)
      kernels.set(spec.id, spec)
    }
  const applies = (ctx: FrameworkVerifyContext) => rules.some((rule) => !ctx.enabledRuleIds || isSelected(rule.id, ctx.enabledRuleIds))
  return {
    ...identity,
    apiVersion: 1,
    packages,
    kernels: [...kernels.values()],
    rules,
    cue: async (ctx) => applies(ctx) && ((await cue?.(ctx)) ?? true),
    verify: async (ctx) => {
      const { options, enabledRuleIds: requested, ...base } = ctx
      const enabledRuleIds = new Set(rules.filter((r) => !requested || isSelected(r.id, requested)).map((r) => r.id))
      if (enabledRuleIds.size === 0) return emptyAnalysis()
      const input: AnalysisInput = {
        ...base,
        project: snapshot(ctx),
        enabledRuleIds,
        ...(options?.rules instanceof Map ? { options: options.rules as NonNullable<AnalysisInput["options"]> } : {}),
      }
      return runSourceBatch(input, async (sources) => {
        const reports: AnalysisReport[] = []
        for (const group of groups) {
          const selected = new Set(group.rules.filter((r) => enabledRuleIds.has(r.id)).map((r) => r.id))
          if (!selected.size) continue
          const report = { findings: [], proved: [], coveredRuleIds: new Set<string>(), trustBoundary: [] }
          await group.run({ ...sources, ...report, opts: { ...input, enabledRuleIds: selected } })
          reports.push(report)
        }
        const merged = mergeAnalyses(reports)
        sources.findings.push(...merged.findings)
        sources.proved.push(...merged.proved)
        sources.trustBoundary.push(...merged.trustBoundary)
        for (const id of merged.coveredRuleIds) sources.coveredRuleIds.add(id)
      })
    },
  }
}
