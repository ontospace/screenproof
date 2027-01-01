// Executable first-party plugins. There is one rule object per public ID.
// A rule can accept both an authored model and a compiler-generated model.
import type { ScreenproofPlugin, ScreenproofRule } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { DEEP_PLUGINS } from "./deep"
import { EXTRACT_PLUGINS } from "./extract"
import { FORMAL_PLUGINS } from "./formal"
import { frameworkAnalyses } from "./frameworks"
import { limits } from "./limits"
import { RULE_METADATA, type RuleCatalogEntry } from "./metadata"
import { browser, fuzz } from "./runtime"
import { syntax } from "./syntax"

const family = (pack: string): string => {
  if (["auto-proof", "ts-dafny", "jsdoc-contracts"].includes(pack)) return "typescript"
  if (pack === "deep/react") return "react"
  return pack.replace(/^(?:framework|deep)\//, "")
}

const assemble = (plugins: readonly ScreenproofPlugin[]) => {
  const compiled = new Map<string, ScreenproofRule>()
  const byPack = new Map<string, ScreenproofRule[]>()
  const metadata = new Map(RULE_METADATA.map((r) => [r.id, r]))
  for (const plugin of plugins) {
    for (const rule of plugin.rules) {
      if (compiled.has(rule.id)) throw new Error("Duplicate compiler rule " + rule.id)
      compiled.set(rule.id, rule)
    }
  }
  for (const plugin of ALL_BUILTIN_PLUGINS) {
    for (const modelRule of plugin.rules) {
      const source = compiled.get(modelRule.id)
      if (!source) {
        compiled.set(modelRule.id, modelRule)
        continue
      }
      if (source === modelRule || (modelRule.analysis && !modelRule.explicitModels)) continue
      const merged: ScreenproofRule = {
        ...modelRule,
        ...source,
        run: modelRule.run,
        explicitModels: true,
        needs: [...new Set([...modelRule.needs, ...source.needs])],
        appliesTo: (project) => source.appliesTo(project) || modelRule.appliesTo(project),
      }
      compiled.set(merged.id, merged)
    }
  }
  const catalog: RuleCatalogEntry[] = []
  for (const [id, rule] of compiled) {
    const data = metadata.get(id) ?? {
      ...rule,
      pack:
        plugins
          .find((p) => p.rules.includes(rule))
          ?.name.split("/")
          .at(-1) ?? "custom",
      summary: rule.title,
      remediation: rule.trustBoundary,
    }
    const pack = family(data.pack)
    const rules = byPack.get(pack) ?? []
    rules.push({ ...rule, pack: data.pack })
    byPack.set(pack, rules)
    catalog.push({ ...data, needs: rule.needs, proofLevel: rule.proofLevel })
  }
  return {
    plugins: [...byPack].map(([name, rules]): ScreenproofPlugin => ({ name: "@ontoapp/screenproof/" + name, version: "1.0.0", rules })),
    catalog,
  }
}

const analyses = () => [...FORMAL_PLUGINS, ...EXTRACT_PLUGINS, ...DEEP_PLUGINS, ...frameworkAnalyses(), syntax, limits, browser, fuzz]
const initial = assemble(analyses())

/** Model callbacks used in a host that has already executed the source phases. */
export const portableModels: readonly ScreenproofPlugin[] = ALL_BUILTIN_PLUGINS.map((plugin) => ({
  ...plugin,
  rules: plugin.rules.flatMap((rule) => {
    if (rule.analysis && !rule.explicitModels) return []
    const { analysis: _analysis, ...model } = rule
    return [{ ...model, pack: plugin.name.slice(plugin.name.lastIndexOf("/") + 1) }]
  }),
}))

export const standardPlugins: readonly ScreenproofPlugin[] = initial.plugins
export const standardCatalog: readonly RuleCatalogEntry[] = initial.catalog
/** Rebuild after registering or replacing a framework adapter. */
export const getStandardPlugins = (): readonly ScreenproofPlugin[] => assemble(analyses()).plugins
export const standardPlugin = (name: string): ScreenproofPlugin => {
  const plugin = standardPlugins.find((p) => p.name === "@ontoapp/screenproof/" + name)
  if (!plugin) throw new RangeError("Unknown Screenproof plugin " + name)
  return plugin
}

export const reactPlugin = standardPlugin("react")
export const effectPlugin = standardPlugin("effect")
export const typescriptPlugin = standardPlugin("typescript")
export const corePlugin = standardPlugin("core")

export const webPlugin = standardPlugin("web")
export const nodePlugin = standardPlugin("node")
