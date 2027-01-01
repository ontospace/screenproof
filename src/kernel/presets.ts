// Preset membership mapping enforced identically by `screenproof check`, `screenproof rules`, and `screenproof init`.
import type { PresetName } from "../kernel/types"
type RuleCatalogEntry = { readonly id: string; readonly pack: string; readonly preset: PresetName }

/** Canonical list of all supported rule preset names. */
export const VALID_PRESETS: readonly PresetName[] = [
  "recommended",
  "strict",
  "backend",
  "frontend",
  "contracts",
  "a11yStrict",
  "securityStrict",
  "compliance",
  "agentic",
  "performance",
  "all",
]

const BACKEND_PACKS = new Set([
  "node",
  "framework/nextjs",
  "framework/http",
  "framework/db",
  "framework/prisma",
  "effect",
  "exact",
  "auto-proof",
  "ts-dafny",
  "jsdoc-contracts",
  "prove",
  "fuzz",
])

const FRONTEND_PACKS = new Set([
  "web",
  "core",
  "react",
  "jsx-audit",
  "browser",
  "auto-proof",
  "ts-dafny",
  "jsdoc-contracts",
  "effect",
  "expo",
  "exact",
  "prove",
  "fuzz",
  "deep/react",
  "deep/concurrency",
  "framework/vue",
  "deep/svelte",
  "solid",
  "angular",
])

const CONTRACT_PACKS = new Set(["auto-proof", "ts-dafny", "jsdoc-contracts", "prove", "fuzz", "exact"])

const CONTRACT_CORE_IDS = new Set(["core/algebra-laws", "core/storage-lenses", "core/statechart", "core/view-soundness"])

const BACKEND_CORE_IDS = new Set(["core/proto-clobber", "core/algebra-laws", "core/session-types", "core/storage-lenses", "core/sanitizer-safety", "core/json-runtime"])

const BACKEND_SECURITY_PREFIXES = ["deep/security/auth/", "deep/security/tenant-purge/", "deep/security/perm/", "deep/security/rsc/"]

const FRONTEND_SECURITY_PREFIXES = ["deep/security/auth/", "deep/security/tenant-purge/", "deep/security/rsc/"]

const BACKEND_SYSTEM_PREFIXES = [
  "deep/systems/resource-leak-",
  "deep/systems/financial-",
  "deep/systems/crdt-",
  "deep/systems/schema-",
  "deep/systems/sab-",
  "deep/systems/checkout-",
]

const FRONTEND_SYSTEM_PREFIXES = ["deep/systems/css-", "deep/systems/resource-leak-", "deep/systems/reducer-", "deep/systems/sab-", "deep/systems/transferable-"]

const startsWithAny = (id: string, prefixes: readonly string[]): boolean => prefixes.some((p) => id.startsWith(p))

const isBackendRule = (entry: RuleCatalogEntry): boolean => {
  if (BACKEND_PACKS.has(entry.pack)) return true
  if (BACKEND_CORE_IDS.has(entry.id)) return true
  if (entry.pack === "deep/security" && startsWithAny(entry.id, BACKEND_SECURITY_PREFIXES)) return true
  return entry.pack === "deep/systems" && startsWithAny(entry.id, BACKEND_SYSTEM_PREFIXES)
}

const isFrontendRule = (entry: RuleCatalogEntry): boolean => {
  if (FRONTEND_PACKS.has(entry.pack)) return true
  if (entry.pack === "deep/jank") return entry.preset === "recommended"
  if (entry.pack === "deep/security" && startsWithAny(entry.id, FRONTEND_SECURITY_PREFIXES)) return true
  return entry.pack === "deep/systems" && startsWithAny(entry.id, FRONTEND_SYSTEM_PREFIXES)
}

const isContractRule = (entry: RuleCatalogEntry): boolean => CONTRACT_PACKS.has(entry.pack) || CONTRACT_CORE_IDS.has(entry.id)

const matchesSinglePreset = (entry: RuleCatalogEntry, preset: PresetName): boolean => {
  if (preset === "all") return true
  // `strict` intentionally excludes `compliance` and `agentic` (enable those explicitly via `extends` or `--preset`/`--profile all`).
  if (preset === "strict")
    return entry.preset === "strict" || entry.preset === "recommended" || entry.preset === "a11yStrict" || entry.preset === "securityStrict" || entry.preset === "performance"
  if (preset === "backend") return isBackendRule(entry)
  if (preset === "frontend") return isFrontendRule(entry)
  if (preset === "contracts") return isContractRule(entry)
  if (preset === "performance") return entry.preset === "performance" || entry.pack === "deep/jank"
  return entry.preset === preset
}

/** Return true when `entry` is enabled by at least one preset in `activePresets`. */
export const isCatalogRuleInPresets = (entry: RuleCatalogEntry, activePresets: ReadonlySet<PresetName>): boolean => {
  if (activePresets.has("all")) return true
  for (const preset of activePresets) {
    if (matchesSinglePreset(entry, preset)) return true
  }
  return false
}
