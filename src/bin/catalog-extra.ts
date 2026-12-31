// lemmascript-exempt(io-adapter): Complete remediation catalog for all non-plugin emitted rule codes (jsx-audit, deep/*, react/*, effect/*, prove/*, browser/*, crawl/*, cap/*).
import { getAllFrameworkCatalogRules, type FrameworkRuleSpec } from "../frameworks/index"
import type { RuleCatalogEntry } from "./catalog"
import { BROWSER_EXTRA_SPECS } from "./catalog-extra-browser"
import { CORE_EXTRA_SPECS, type ExtraSpec } from "./catalog-extra-core"
import { DEEP_A_EXTRA_SPECS } from "./catalog-extra-deep-a"
import { DEEP_B_EXTRA_SPECS } from "./catalog-extra-deep-b"
import { DEEP_SECURITY_EXTRA_SPECS } from "./catalog-extra-deep-security"

const CATEGORY_PRESET: Readonly<Record<string, RuleCatalogEntry["preset"]>> = {
  a11y: "a11yStrict",
  security: "securityStrict",
  compliance: "compliance",
  performance: "performance",
}

const SEVERITY_MAP: Readonly<Record<string, RuleCatalogEntry["defaultSeverity"]>> = {
  warning: "warn",
  inconclusive: "warn",
  error: "error",
}

const resolveCategory = (cat: string): RuleCatalogEntry["category"] => (cat === "correctness" ? "correctness" : "policy")
const resolvePreset = (cat: string, explicit?: RuleCatalogEntry["preset"]): RuleCatalogEntry["preset"] => explicit ?? CATEGORY_PRESET[cat] ?? "recommended"
const resolveSev = (raw: string): RuleCatalogEntry["defaultSeverity"] => SEVERITY_MAP[raw] ?? "error"

const fromRuleSpec = (spec: FrameworkRuleSpec): RuleCatalogEntry => ({
  id: spec.id,
  pack: spec.pack,
  title: spec.title,
  category: resolveCategory(spec.category),
  preset: resolvePreset(spec.category, spec.preset),
  defaultSeverity: resolveSev(spec.severity),
  proofLevel: spec.proofLevel,
  trustBoundary: `Static or runtime check emitted by ${spec.pack}.`,
  needs: spec.needs,
  summary: spec.title,
  remediation: spec.remediation,
})

const fromExtraTuple = (item: ExtraSpec): RuleCatalogEntry => {
  const [id, pack, category, rawSeverity, proofLevel, needs, title, remediation] = item
  return {
    id,
    pack,
    title,
    category: resolveCategory(category),
    preset: resolvePreset(category),
    defaultSeverity: resolveSev(rawSeverity),
    proofLevel,
    trustBoundary: `Static or runtime check emitted by ${pack}.`,
    needs,
    summary: title,
    remediation,
  }
}

const EXTRA_SPECS: readonly ExtraSpec[] = [...CORE_EXTRA_SPECS, ...BROWSER_EXTRA_SPECS, ...DEEP_A_EXTRA_SPECS, ...DEEP_SECURITY_EXTRA_SPECS, ...DEEP_B_EXTRA_SPECS]

/** Build catalog entries for all non-plugin emitted rule codes, merging any rules contributed by framework plugins. */
export const getExtraCatalogEntries = (): readonly RuleCatalogEntry[] => {
  const seen = new Set<string>()
  const out: RuleCatalogEntry[] = []
  const push = (entry: RuleCatalogEntry): void => {
    if (seen.has(entry.id)) return
    seen.add(entry.id)
    out.push(entry)
  }
  for (const spec of EXTRA_SPECS) push(fromExtraTuple(spec))
  for (const rule of getAllFrameworkCatalogRules()) push(fromRuleSpec(rule))
  return out
}

/** Static catalog snapshot for all non-plugin emitted rule codes. */
export const EXTRA_CATALOG_ENTRIES: readonly RuleCatalogEntry[] = getExtraCatalogEntries()
