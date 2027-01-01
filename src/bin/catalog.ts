// Public catalog is assembled from the same plugins that execute the analyses.
import type { PresetName } from "../kernel/types"
import { standardCatalog } from "../standard/index"
import type { RuleCatalogEntry } from "../standard/metadata"
import { isCatalogRuleInPresets } from "./presets-map"
export type { RuleCatalogEntry }
/** Complete rule catalog covering all built-in plugins and all emitted verifier codes. */
export const RULE_CATALOG: readonly RuleCatalogEntry[] = standardCatalog

const RULE_MAP = new Map<string, RuleCatalogEntry>(RULE_CATALOG.map((r) => [r.id, r]))

/** Look up a rule entry by exact ID. */
export const findRuleById = (ruleId: string): RuleCatalogEntry | undefined => RULE_MAP.get(ruleId)

/** Filter rule entries matching a single named preset. */
export const filterRulesByPreset = (preset: PresetName): readonly RuleCatalogEntry[] =>
  preset === "all" ? RULE_CATALOG : RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set([preset])))

/** Filter rule entries matching a CLI profile (`fast`, `standard`, `strict`, `all`). */
export const filterRulesByProfile = (profile: "fast" | "standard" | "strict" | "all"): readonly RuleCatalogEntry[] => {
  if (profile === "all") return RULE_CATALOG
  if (profile === "strict") return RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set(["strict"])))
  if (profile === "fast") return RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set(["recommended"])) && !r.needs.includes("bayleaf") && !r.needs.includes("smt"))
  return RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set(["recommended"])))
}
