// Registry and runner for modular Screenproof framework plugins.
import { filterAsync } from "../lang/ts/async"
import { createPluginAstSync, type PluginAstFile } from "../plugins/ast"
import { checkAnalysisEvidence } from "../kernel/analysis-evidence"
import { isSelected, mergeAnalyses } from "../kernel/analysis"
import { receiptCursor, type TrustBoundaryItem } from "../receipt"
import { createAstCache, loadTypeScript, type TsModule } from "../verify/ast-utils"
import type { FrameworkKernelSpec, FrameworkPhase, FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "./types"

const registry = new Map<string, FrameworkPlugin>()

const shipped = new WeakSet<FrameworkPlugin>()
export const installFramework = (plugin: FrameworkPlugin): void => {
  shipped.add(Object.freeze(plugin))
  registry.set(plugin.id, plugin)
}

/** Validate external reports before they enter either analysis pipeline. */
export const runFramework = async (plugin: FrameworkPlugin, ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  if (shipped.has(plugin)) return plugin.verify(ctx)
  const selected = new Set(plugin.rules.filter((r) => !ctx.enabledRuleIds || isSelected(r.id, ctx.enabledRuleIds)).map((r) => r.id))
  const start = receiptCursor()
  const raw = await plugin.verify({ ...ctx, enabledRuleIds: new Set(selected) })
  return checkAnalysisEvidence({ ...raw, proved: raw.proved ?? [], coveredRuleIds: raw.coveredRuleIds ?? new Set(), trustBoundary: raw.trustBoundary ?? [] }, selected, start)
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

/** Attach a shared-cache `parseAst(file)` helper to a `FrameworkVerifyContext` if one is not already set. */
export const withFrameworkParseAst = (ctx: FrameworkVerifyContext, ts: TsModule | undefined): FrameworkVerifyContext => {
  if (ctx.parseAst !== undefined || ts === undefined) return ctx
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
    parsedCache.set(file.path, { code: file.code, ast })
    return await ast
  }
  return { ...ctx, astCache: sharedAstCache, parseAst }
}

/** Run matching framework plugins for a given phase (or all phases) and merge their outputs. */
export const runFrameworkPlugins = async (ctx: FrameworkVerifyContext, phase?: FrameworkPhase): Promise<FrameworkVerifyOutput> => {
  const ts = ctx.parseAst !== undefined ? undefined : await loadTypeScript()
  const enriched = withFrameworkParseAst(ctx, ts)
  const active = await filterAsync(getFrameworkPlugins(phase), async (plugin) => await plugin.cue(enriched))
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
