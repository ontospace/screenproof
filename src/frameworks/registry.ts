// Registry and runner for modular Screenproof framework plugins.
import { filterAsync } from "../lang/ts/async"
import { createPluginAstSync, type PluginAstFile } from "../plugins/ast"
import { checkAnalysisEvidence } from "../kernel/analysis-evidence"
import { isSelected, mergeAnalyses } from "../kernel/analysis"
import { cachePromise, createSourceAccess, filesIn, hasLanguage, inheritLanguages, trackSources, unreportedGaps } from "../kernel/project-sources"
import type { ProjectSnapshot } from "../kernel/types"
import { readSource } from "../lang/sources"
import { receiptCursor, type TrustBoundaryItem } from "../receipt"
import { createAstCache, loadTypeScript, type TsModule } from "../verify/ast-utils"
import type {
  FrameworkAuthorContext,
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkRuleSpec,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
} from "./types"

const registry = new Map<string, FrameworkPlugin>()

const shipped = new WeakSet<FrameworkPlugin>()
export const installFramework = (plugin: FrameworkPlugin): void => {
  shipped.add(Object.freeze(plugin))
  registry.set(plugin.id, plugin)
}

const projectOf = (ctx: FrameworkVerifyContext): ProjectSnapshot => {
  if (ctx.project) return ctx.project
  const sources = new Map([...ctx.tsxFiles, ...ctx.codeFiles].map((file) => [file.path, file.code]))
  return { rootDir: ".", files: [...new Set([...ctx.allProjectPaths, ...sources.keys()])], readFile: (path) => sources.get(path) }
}

/** Attach `source` and `files` if they are not already set. */
export const withFrameworkSources = (ctx: FrameworkVerifyContext, plugin?: Pick<FrameworkPlugin, "languages">): FrameworkAuthorContext => {
  const { parseAst, signal } = ctx
  const project = projectOf(ctx)
  return {
    ...ctx,
    source: ctx.source ?? createSourceAccess(project, { read: readSource, ...(parseAst ? { parseAst } : {}), ...(signal ? { signal } : {}) }),
    files: (query) => filesIn(project.files, query?.languages ?? plugin?.languages),
  }
}

/** Selected rules whose languages the project has. */
const activeRules = (plugin: FrameworkPlugin, ctx: FrameworkVerifyContext): FrameworkPlugin["rules"] => {
  const { files } = projectOf(ctx)
  return inheritLanguages(plugin).rules.filter((r) => (!ctx.enabledRuleIds || isSelected(r.id, ctx.enabledRuleIds)) && hasLanguage(files, r.languages))
}

/** Validate external reports before they enter either analysis pipeline. */
export const runFramework = async (plugin: FrameworkPlugin, ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  if (shipped.has(plugin)) return plugin.verify(ctx)
  const rules = activeRules(plugin, ctx)
  const selected = new Set(rules.map((r) => r.id))
  if (selected.size === 0 && plugin.rules.length > 0) return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
  const start = receiptCursor()
  const sources = withFrameworkSources(ctx, plugin)
  const tracked = trackSources(sources.source, ctx.options)
  const raw = await plugin.verify({ ...sources, source: tracked.source, enabledRuleIds: new Set(selected) })
  const report = checkAnalysisEvidence(
    { ...raw, proved: raw.proved ?? [], coveredRuleIds: raw.coveredRuleIds ?? new Set(), trustBoundary: [...(raw.trustBoundary ?? []), ...tracked.boundaries.values()] },
    selected,
    start
  )
  // `verify` serves every rule in one call, so a gap applies to each rule that reads the language of the file.
  const gaps = rules.flatMap(({ id, languages }) =>
    unreportedGaps(
      tracked.gaps.values(),
      report.findings.filter((finding) => finding.code === id)
    )
      .filter(({ language }) => language === undefined || languages === undefined || languages.includes(language))
      .map(({ location, message }) => ({ code: id, location, message, severity: "inconclusive" as const, level: "unverified" as const }))
  )
  if (gaps.length === 0) return report
  const open = new Set(gaps.map(({ code }) => code))
  return { ...report, findings: [...report.findings, ...gaps], proved: report.proved.filter((claim) => !open.has(claim.ruleId ?? claim.subject)) }
}

/** Register (or replace by `id`) a framework plugin. */
export const registerFrameworkPlugin = (plugin: FrameworkPlugin): void => {
  registry.set(plugin.id, plugin)
}

/** Remove a registered framework plugin by `id`. Returns true if removed. */
export const unregisterFrameworkPlugin = (id: string): boolean => registry.delete(id)

/** Return all currently registered framework plugins in registration order. */
export const getFrameworkPlugins = (phase?: FrameworkPhase): readonly FrameworkPlugin[] => {
  const all = [...registry.values()]
  return phase === undefined ? all : all.filter((p) => p.phase === phase)
}

/** Look up a single framework plugin by `id`. */
export const getFrameworkPlugin = (id: string): FrameworkPlugin | undefined => registry.get(id)

/** Return all kernel specs contributed by registered framework plugins. */
export const getAllFrameworkKernelSpecs = (): readonly FrameworkKernelSpec[] => [...registry.values()].flatMap((p) => p.kernels)

/** Return all catalog rules contributed by registered framework plugins. */
export const getAllFrameworkCatalogRules = (): readonly FrameworkRuleSpec[] => [...registry.values()].flatMap((p) => p.rules)

const mergeTrust = (target: TrustBoundaryItem[], seen: Set<string>, items: readonly TrustBoundaryItem[]): void => {
  for (const item of items) {
    if (seen.has(item.surface)) continue
    seen.add(item.surface)
    target.push(item)
  }
}

/** Attach a shared-cache `parseAst(file)` helper, `source` and `files` to a `FrameworkVerifyContext` if they are not already set. */
export const withFrameworkParseAst = (ctx: FrameworkVerifyContext, ts: TsModule | undefined): FrameworkVerifyContext => {
  if (ctx.parseAst !== undefined || ts === undefined) return withFrameworkSources(ctx)
  const sharedAstCache = ctx.astCache ?? createAstCache(ts)
  const fileIndex = new Map<string, FrameworkSourceFile>()
  for (const f of ctx.codeFiles) fileIndex.set(f.path, f)
  for (const f of ctx.tsxFiles) {
    if (!fileIndex.has(f.path)) fileIndex.set(f.path, f)
  }
  const parsedCache = new Map<string, { readonly code: string; readonly ast: Promise<PluginAstFile> }>()
  const resolveFile = (fileOrPath: string | FrameworkSourceFile): FrameworkSourceFile | undefined => {
    if (typeof fileOrPath !== "string") return fileOrPath
    const indexed = fileIndex.get(fileOrPath)
    if (indexed !== undefined) return indexed
    const code = ctx.project?.readFile(fileOrPath)
    return code !== undefined ? { path: fileOrPath, code } : undefined
  }
  const parseAst = async (fileOrPath: string | FrameworkSourceFile): Promise<PluginAstFile | undefined> => {
    const file = resolveFile(fileOrPath)
    if (file === undefined) return undefined
    const hit = parsedCache.get(file.path)
    if (hit !== undefined && hit.code === file.code) return await hit.ast
    const ast = createPluginAstSync(ts, file.path, file.code, file.sourceFile, sharedAstCache)
    cachePromise(parsedCache, file.path, { code: file.code, ast }, ast)
    return await ast
  }
  return withFrameworkSources({ ...ctx, astCache: sharedAstCache, parseAst })
}

/** Run matching framework plugins for a given phase (or all phases) and merge their outputs. */
export const runFrameworkPlugins = async (ctx: FrameworkVerifyContext, phase?: FrameworkPhase): Promise<FrameworkVerifyOutput> => {
  const ts = ctx.parseAst !== undefined ? undefined : await loadTypeScript()
  const enriched = withFrameworkParseAst(ctx, ts)
  const active = await filterAsync(
    getFrameworkPlugins(phase),
    async (plugin) => (plugin.rules.length === 0 || activeRules(plugin, enriched).length > 0) && (await plugin.cue(enriched))
  )
  const results = await Promise.all(active.map(async (plugin) => runFramework(plugin, enriched)))
  const { findings, proved } = mergeAnalyses(results)
  const coveredRuleIds = new Set<string>()
  const trustBoundary: TrustBoundaryItem[] = []
  const seenTrust = new Set<string>()
  for (const res of results) {
    for (const id of res.coveredRuleIds ?? []) coveredRuleIds.add(id)
    mergeTrust(trustBoundary, seenTrust, res.trustBoundary ?? [])
  }
  return { findings, proved, coveredRuleIds, trustBoundary }
}
