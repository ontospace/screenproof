// lemmascript-exempt(io-adapter): Complete remediation catalog for all non-plugin emitted rule codes (jsx-audit, deep/*, react/*, effect/*, prove/*, browser/*, crawl/*, cap/*).
import { getAllFrameworkCatalogRules } from "../frameworks/index"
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

const toCatalogEntry = ([id, pack, category, rawSeverity, proofLevel, needs, title, remediation]: ExtraSpec): RuleCatalogEntry => ({
  id,
  pack,
  title,
  category: category === "correctness" ? "correctness" : "policy",
  preset: CATEGORY_PRESET[category] ?? "recommended",
  defaultSeverity: SEVERITY_MAP[rawSeverity] ?? "error",
  proofLevel,
  trustBoundary: `Static or runtime check emitted by ${pack}.`,
  needs,
  summary: title,
  remediation,
})

const EXTRA_SPECS: readonly ExtraSpec[] = [...CORE_EXTRA_SPECS, ...BROWSER_EXTRA_SPECS, ...DEEP_A_EXTRA_SPECS, ...DEEP_SECURITY_EXTRA_SPECS, ...DEEP_B_EXTRA_SPECS]

/** Build catalog entries for all non-plugin emitted rule codes, merging any rules contributed by framework plugins. */
export const getExtraCatalogEntries = (): readonly RuleCatalogEntry[] => {
  const seen = new Set<string>()
  const out: RuleCatalogEntry[] = []
  const push = (spec: ExtraSpec): void => {
    if (seen.has(spec[0])) return
    seen.add(spec[0])
    out.push(toCatalogEntry(spec))
  }
  for (const spec of EXTRA_SPECS) push(spec)
  for (const rule of getAllFrameworkCatalogRules()) push(rule as ExtraSpec)
  return out
}

/** Static catalog snapshot for all non-plugin emitted rule codes. */
export const EXTRA_CATALOG_ENTRIES: readonly RuleCatalogEntry[] = getExtraCatalogEntries()
