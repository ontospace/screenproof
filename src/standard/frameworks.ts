import { getFrameworkPlugins } from "../frameworks/index"
import { attachFrameworkImports, runFramework, withFrameworkParseAst } from "../frameworks/registry"
import type { FrameworkPhase, FrameworkPlugin, InternalFrameworkVerifyContext } from "../frameworks/types"
import type { TrustBoundaryItem } from "../receipt"
import { createVcCache } from "../verify/cache"
import { fromRuleSpec } from "./catalog-extra"
import { sourceBatch, type SourceBatch } from "./define"
import { routesOf } from "./routing"

// sourceIndex shares an immutable codeFiles array only within one snapshot.
// Share one in-flight module resolution pass across parallel framework plugins.
const importResolutions = new WeakMap<
  SourceBatch["codeFiles"],
  {
    readonly project: SourceBatch["opts"]["project"]
    readonly ts: SourceBatch["ts"]
    readonly promise: ReturnType<typeof attachFrameworkImports>
  }
>()
const emittedImportBoundaries = new WeakSet<SourceBatch["codeFiles"]>()

const importsOf = (ctx: SourceBatch): ReturnType<typeof attachFrameworkImports> => {
  const project = ctx.opts.project
  const prior = importResolutions.get(ctx.codeFiles)
  if (prior?.project === project && prior.ts === ctx.ts) return prior.promise
  const baseCtx: InternalFrameworkVerifyContext = {
    project,
    codeFiles: ctx.codeFiles,
    tsxFiles: ctx.tsxFiles,
    astCache: ctx.astCache,
    allProjectPaths: ctx.opts.allProjectPaths ?? project.files,
    ...(ctx.opts.signal !== undefined ? { signal: ctx.opts.signal } : {}),
  }
  const promise = attachFrameworkImports(baseCtx, ctx.ts)
  importResolutions.set(ctx.codeFiles, { project, ts: ctx.ts, promise })
  promise.catch(() => {
    if (importResolutions.get(ctx.codeFiles)?.promise === promise) importResolutions.delete(ctx.codeFiles)
  })
  return promise
}

const pushUniqueTrust = (target: TrustBoundaryItem[], items: readonly TrustBoundaryItem[]): void => {
  const seen = new Set(target.map((item) => item.surface + "\0" + item.reason))
  for (const item of items) {
    const key = item.surface + "\0" + item.reason
    if (seen.has(key)) continue
    seen.add(key)
    target.push(item)
  }
}

export const asAnalysisPlugin = (plugin: FrameworkPlugin) =>
  sourceBatch(plugin.id, plugin.rules.map(fromRuleSpec), plugin.phase, async (ctx) => {
    const { opts, codeFiles, tsxFiles, astCache, ts } = ctx
    const { options: ruleOptions, authFunctions, ...runtime } = opts
    const options = { ...(authFunctions?.length ? { authFunctions } : {}), ...(ruleOptions ? { rules: ruleOptions } : {}) }
    const baseInput: InternalFrameworkVerifyContext = {
      ...runtime,
      codeFiles,
      tsxFiles,
      astCache,
      options,
      allProjectPaths: opts.allProjectPaths ?? opts.project.files,
      cache: opts.cache ?? createVcCache(),
      ...(plugin.phase === "extract" && (plugin.id === "expo" || plugin.kernels.length === 0) ? { extractedRoutes: (await routesOf(ctx)).entries } : {}),
    }
    // Check cue before resolving workspace/tsconfig imports; no framework cue inspects imports or externalWorkspaceFiles.
    if (!(await plugin.cue(withFrameworkParseAst(baseInput, ts)))) return
    const linked = await importsOf(ctx)
    const enriched = withFrameworkParseAst(
      {
        ...baseInput,
        codeFiles: linked.ctx.codeFiles,
        tsxFiles: linked.ctx.tsxFiles,
        ...(linked.ctx.externalWorkspaceFiles !== undefined ? { externalWorkspaceFiles: linked.ctx.externalWorkspaceFiles } : {}),
      },
      ts
    )
    if (linked.boundaries.length > 0 && !emittedImportBoundaries.has(ctx.codeFiles)) {
      emittedImportBoundaries.add(ctx.codeFiles)
      pushUniqueTrust(ctx.trustBoundary, linked.boundaries)
    }
    const report = await runFramework(plugin, enriched)
    ctx.findings.push(...report.findings)
    ctx.proved.push(...report.proved)
    pushUniqueTrust(ctx.trustBoundary, report.trustBoundary)
    for (const id of report.coveredRuleIds) ctx.coveredRuleIds.add(id)
  })

export const frameworkAnalyses = (phase?: FrameworkPhase) => getFrameworkPlugins(phase).map(asAnalysisPlugin)
