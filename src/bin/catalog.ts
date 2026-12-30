// lemmascript-exempt(io-adapter): Derives CLI rule catalog directly from ALL_BUILTIN_PLUGINS so `rules` and `explain` expose all 50 live rules.
import type { PresetName, RuleCategory, RuleSeverity } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import type { ProofLevel } from "../receipt"

/** Static rule metadata exposed by `screenproof rules` and `screenproof explain`. */
export interface RuleCatalogEntry {
  readonly id: string
  readonly pack: string
  readonly title: string
  readonly category: RuleCategory
  readonly preset: PresetName
  readonly defaultSeverity: RuleSeverity
  readonly proofLevel: ProofLevel
  readonly trustBoundary: string
  readonly needs: readonly string[]
  readonly summary: string
  readonly remediation: string
}

const PACK_REMEDIATION: Readonly<Record<string, string>> = {
  core: "Fix the violated invariant or state/layout/protocol specification and re-run `screenproof check`.",
  react: "Guard effect lifecycles, updater purity, and async cancellation paths inside the component or hook.",
  "a11y-strict": "Adjust contrast, layout reflow, focus visibility, aria-live cadence, motion, or RTL/BiDi tokens.",
  "security-strict": "Enforce strict origin checks, sanitization dominance, CSP headers, taint isolation, or ocap bounds.",
  compliance: "Align consent/cancel symmetry, prominence parity, pricing disclosures, and field visibility.",
  agentic: "Enforce dual-lattice IFC, human-in-the-loop confirmation gates, monotonic privilege, and grounding.",
  performance: "Bound DOM cardinality, eliminate layout shift sources, and preserve monotonic streaming states.",
}

/** All built-in rules across the 7 Screenproof plugin packs. */
export const RULE_CATALOG: readonly RuleCatalogEntry[] = ALL_BUILTIN_PLUGINS.flatMap((plugin) => {
  const pack = plugin.name.replace(/^@ontoapp\/screenproof\//, "")
  const remediation = PACK_REMEDIATION[pack] ?? "Resolve the reported violation and re-run `screenproof check`."
  return plugin.rules.map((rule) => ({
    id: rule.id,
    pack,
    title: rule.title,
    category: rule.category,
    preset: rule.preset,
    defaultSeverity: rule.defaultSeverity,
    proofLevel: rule.proofLevel,
    trustBoundary: rule.trustBoundary,
    needs: rule.needs,
    summary: rule.title,
    remediation,
  }))
})

const RULE_MAP = new Map<string, RuleCatalogEntry>(RULE_CATALOG.map((r) => [r.id, r]))

/** Look up a rule entry by exact ID. */
export const findRuleById = (ruleId: string): RuleCatalogEntry | undefined => RULE_MAP.get(ruleId)

/** Filter rule entries matching a CLI profile (`fast`, `standard`, `strict`, `all`). */
export const filterRulesByProfile = (profile: "fast" | "standard" | "strict" | "all"): readonly RuleCatalogEntry[] => {
  if (profile === "all" || profile === "strict") return RULE_CATALOG
  if (profile === "fast") return RULE_CATALOG.filter((r) => r.category === "correctness" && !r.needs.includes("bayleaf") && !r.needs.includes("smt"))
  return RULE_CATALOG.filter((r) => r.category === "correctness")
}
