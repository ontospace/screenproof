// lemmascript-exempt(io-adapter): Registry and runner for modular Screenproof framework plugins.
import type { TrustBoundaryItem } from "../receipt"
import type { FrameworkCatalogRule, FrameworkKernelSpec, FrameworkPhase, FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "./types"

const registry = new Map<string, FrameworkPlugin>()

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
export const getAllFrameworkCatalogRules = (): readonly FrameworkCatalogRule[] => [...registry.values()].flatMap((p) => p.rules)

const mergeTrust = (target: TrustBoundaryItem[], seen: Set<string>, items: readonly TrustBoundaryItem[]): void => {
  for (const item of items) {
    if (seen.has(item.surface)) continue
    seen.add(item.surface)
    target.push(item)
  }
}

/** Run matching framework plugins for a given phase (or all phases) and merge their outputs. */
export const runFrameworkPlugins = async (ctx: FrameworkVerifyContext, phase?: FrameworkPhase): Promise<FrameworkVerifyOutput> => {
  const active = getFrameworkPlugins(phase).filter((plugin) => plugin.cue(ctx))
  const results = await Promise.all(active.map((plugin) => plugin.verify(ctx)))
  const findings = results.flatMap((r) => r.findings)
  const proved = results.flatMap((r) => r.proved)
  const coveredRuleIds = new Set<string>()
  const trustBoundary: TrustBoundaryItem[] = []
  const seenTrust = new Set<string>()
  for (const res of results) {
    for (const id of res.coveredRuleIds) coveredRuleIds.add(id)
    mergeTrust(trustBoundary, seenTrust, res.trustBoundary)
  }
  return { findings, proved, coveredRuleIds, trustBoundary }
}
