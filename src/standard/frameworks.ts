import { getFrameworkPlugins } from "../frameworks/index"
import { runFramework, withFrameworkParseAst } from "../frameworks/registry"
import type { FrameworkPhase, FrameworkPlugin, InternalFrameworkVerifyContext } from "../frameworks/types"
import { createVcCache } from "../verify/cache"
import { fromRuleSpec } from "./catalog-extra"
import { sourceBatch } from "./define"
import { routesOf } from "./routing"

export const asAnalysisPlugin = (plugin: FrameworkPlugin) =>
  sourceBatch(plugin.id, plugin.rules.map(fromRuleSpec), plugin.phase, async (ctx) => {
    const { opts, codeFiles, tsxFiles, astCache, ts } = ctx
    const { options: ruleOptions, authFunctions, ...runtime } = opts
    const options = { ...(authFunctions?.length ? { authFunctions } : {}), ...(ruleOptions ? { rules: ruleOptions } : {}) }
    const input: InternalFrameworkVerifyContext = {
      ...runtime,
      codeFiles,
      tsxFiles,
      astCache,
      options,
      allProjectPaths: opts.allProjectPaths ?? opts.project.files,
      cache: opts.cache ?? createVcCache(),
      ...(plugin.phase === "extract" && (plugin.id === "expo" || plugin.kernels.length === 0) ? { extractedRoutes: (await routesOf(ctx)).entries } : {}),
    }
    const enriched = withFrameworkParseAst(input, ts)
    if (!(await plugin.cue(enriched))) return
    const report = await runFramework(plugin, enriched)
    ctx.findings.push(...report.findings)
    ctx.proved.push(...report.proved)
    ctx.trustBoundary.push(...report.trustBoundary)
    for (const id of report.coveredRuleIds) ctx.coveredRuleIds.add(id)
  })

export const frameworkAnalyses = (phase?: FrameworkPhase) => getFrameworkPlugins(phase).map(asAnalysisPlugin)
