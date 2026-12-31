// lemmascript-exempt(io-adapter): Complete remediation catalog for all non-plugin emitted rule codes (jsx-audit, deep/*, react/*, effect/*, prove/*, browser/*, crawl/*, cap/*).
import type { RuleCatalogEntry } from "./catalog"
import { BROWSER_EXTRA_SPECS } from "./catalog-extra-browser"
import { CORE_EXTRA_SPECS, type ExtraSpec } from "./catalog-extra-core"
import { DEEP_A_EXTRA_SPECS } from "./catalog-extra-deep-a"
import { DEEP_B_EXTRA_SPECS } from "./catalog-extra-deep-b"
import { DEEP_SECURITY_EXTRA_SPECS } from "./catalog-extra-deep-security"

const EXTRA_SPECS: readonly ExtraSpec[] = [...CORE_EXTRA_SPECS, ...BROWSER_EXTRA_SPECS, ...DEEP_A_EXTRA_SPECS, ...DEEP_SECURITY_EXTRA_SPECS, ...DEEP_B_EXTRA_SPECS]

/** Build catalog entries for all non-plugin emitted rule codes. */
export const EXTRA_CATALOG_ENTRIES: readonly RuleCatalogEntry[] = EXTRA_SPECS.map(([id, pack, category, rawSeverity, proofLevel, needs, title, remediation]) => ({
  id,
  pack,
  title,
  category: category === "correctness" ? "correctness" : "policy",
  preset:
    category === "a11y"
      ? "a11yStrict"
      : category === "security"
        ? "securityStrict"
        : category === "compliance"
          ? "compliance"
          : category === "performance"
            ? "performance"
            : "recommended",
  defaultSeverity: rawSeverity === "warning" || rawSeverity === "inconclusive" ? "warn" : rawSeverity,
  proofLevel,
  trustBoundary: `Static or runtime check emitted by ${pack}.`,
  needs,
  summary: title,
  remediation,
}))
