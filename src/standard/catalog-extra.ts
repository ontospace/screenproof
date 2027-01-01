// Complete remediation catalog for all non-plugin emitted rule codes (jsx-audit, deep/*, react/*, effect/*, prove/*, browser/*, crawl/*, cap/*).
import { BUILTIN_FRAMEWORK_PLUGINS, getAllFrameworkCatalogRules, type FrameworkRuleSpec } from "../frameworks/index"
import type { RuleCatalogEntry } from "./metadata"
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

const describeTrustBoundary = (pack: string, proofLevel: RuleCatalogEntry["proofLevel"]): string => {
  switch (proofLevel) {
    case "smt-proved":
      return `Verified by the ${pack} analyzer with SMT/Bayleaf solver proof over the extracted model; unmodeled dynamic runtime behavior stays outside scope.`
    case "model-checked":
      return `Model-checked over the bounded finite state or graph model extracted by ${pack}; unbounded runtime states stay outside scope.`
    case "bounded-model-checked":
      return `Bounded model-checked by ${pack} up to its configured transition or depth bound.`
    case "interval-proved":
      return `Verified with outward-rounded interval arithmetic by ${pack} over statically resolved inputs.`
    case "property-checked":
      return `Property-checked by ${pack} via deterministic seeded exploration; unexplored paths may still fail.`
    case "static-ir-proved":
      return `Static IR/CFG check emitted by ${pack}; depends on conservative AST extraction and modeled API semantics.`
    case "oracle-checked":
      return `Checked by runtime/scan oracle (${pack}) against observed artifacts or execution limits.`
    case "ast-pattern":
    default:
      return `Static AST/pattern check emitted by ${pack}; dynamic constructs outside static syntax are not modeled.`
  }
}

const alignNeedsWithProofLevel = (pack: string, proofLevel: RuleCatalogEntry["proofLevel"], needs: readonly string[]): readonly string[] => {
  if (pack === "effect" && proofLevel === "model-checked" && !needs.includes("model-checker") && !needs.includes("bayleaf")) {
    return [...needs, "model-checker"]
  }
  return needs
}

export const fromRuleSpec = (spec: FrameworkRuleSpec): RuleCatalogEntry => ({
  id: spec.id,
  pack: spec.pack,
  title: spec.title,
  category: resolveCategory(spec.category),
  preset: resolvePreset(spec.category, spec.preset),
  defaultSeverity: resolveSev(spec.severity),
  proofLevel: spec.proofLevel,
  trustBoundary: spec.trustBoundary ?? describeTrustBoundary(spec.pack, spec.proofLevel),
  needs: alignNeedsWithProofLevel(spec.pack, spec.proofLevel, spec.needs),
  summary: spec.summary ?? spec.title,
  remediation: spec.remediation,
})

const fromExtraTuple = (item: ExtraSpec): RuleCatalogEntry => {
  const [id, pack, category, rawSeverity, proofLevel, needs, title, remediation, explicitPreset] = item
  return {
    id,
    pack,
    title,
    category: resolveCategory(category),
    preset: resolvePreset(category, explicitPreset),
    defaultSeverity: resolveSev(rawSeverity),
    proofLevel,
    trustBoundary: describeTrustBoundary(pack, proofLevel),
    needs: alignNeedsWithProofLevel(pack, proofLevel, needs),
    summary: title,
    remediation,
  }
}

const CONTRACT_STATUS_SPECS: readonly ExtraSpec[] = [
  [
    "ts/contract-error",
    "ts-dafny",
    "correctness",
    "inconclusive",
    "smt-proved",
    ["ast", "bayleaf"],
    "Native //@ contract could not be lowered or verified conclusively",
    "Simplify unsupported constructs in the contract function or inspect the diagnostic detail.",
  ],
  [
    "ts/contract-unavailable",
    "ts-dafny",
    "correctness",
    "inconclusive",
    "smt-proved",
    ["bayleaf"],
    "Native //@ contract verification unavailable because solver or compiler is missing",
    "Ensure bundled `@ontoapp/bayleaf` can auto-download its native addon, set `BAYLEAF_MODE=wasm`, or optionally set `Z3_PATH` / `BAYLEAF_PATH`.",
  ],
  [
    "prove/inconclusive",
    "prove",
    "correctness",
    "inconclusive",
    "smt-proved",
    ["bayleaf"],
    "UI machine formal proof returned inconclusive or solver unavailable",
    "Ensure bundled `@ontoapp/bayleaf` can auto-download its native addon, set `BAYLEAF_MODE=wasm` (or optional `Z3_PATH` / `BAYLEAF_PATH`), or simplify the machine invariant.",
  ],
  [
    "screenproof/effect-kernel-pipeline-effect",
    "effect",
    "correctness",
    "error",
    "bounded-model-checked",
    ["ast", "model-checker"],
    "Effect operator pipeline violates concurrency, resource, or error-handling invariant",
    "Ensure forked fibers are interrupted, acquireRelease resources are scoped, queues/buffers are bounded, and tagged errors are handled.",
  ],
  [
    "screenproof/effect-kernel-pipeline-stream",
    "effect",
    "correctness",
    "error",
    "bounded-model-checked",
    ["ast", "model-checker"],
    "Effect Stream operator pipeline violates cleanup, backpressure, or concurrency invariant",
    "Add Stream.ensuring/scoped finalizers, bound buffers with explicit backpressure, and prefer switchMap over unbounded flatMap.",
  ],
]

const EXTRA_SPECS: readonly ExtraSpec[] = [
  ...CORE_EXTRA_SPECS,
  ...CONTRACT_STATUS_SPECS,
  ...BROWSER_EXTRA_SPECS,
  ...DEEP_A_EXTRA_SPECS,
  ...DEEP_SECURITY_EXTRA_SPECS,
  ...DEEP_B_EXTRA_SPECS,
]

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
  for (const plugin of BUILTIN_FRAMEWORK_PLUGINS) {
    for (const rule of plugin.rules) push(fromRuleSpec(rule))
  }
  for (const rule of getAllFrameworkCatalogRules()) push(fromRuleSpec(rule))
  return out
}

/** Static catalog snapshot for all non-plugin emitted rule codes. */
export const EXTRA_CATALOG_ENTRIES: readonly RuleCatalogEntry[] = getExtraCatalogEntries()
