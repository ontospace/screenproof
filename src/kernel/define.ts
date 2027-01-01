import { isCatalogRuleInPresets } from "./presets"
// Declarative plugin, rule, config, preset builders and zero-dep option validation.
import { allowsAdditionalProperty, isNumberInBounds, satisfiesRequired } from "./options-rules"
import type { OptionPropertySchema, OptionSchema, PresetName, ProjectSnapshot, RuleSetting, RuleSeverity, ScreenproofConfig, ScreenproofPlugin, ScreenproofRule } from "./types"

/** Return true when `project.frameworks` contains the given framework ID. */
export const hasFramework = (project: ProjectSnapshot, id: string): boolean => project.frameworks?.includes(id) === true

/** Preset identifiers recognized by `screenproof.config.*` and `--profile`. */
export const presets: { readonly [K in PresetName]: K } = {
  recommended: "recommended",
  strict: "strict",
  backend: "backend",
  frontend: "frontend",
  contracts: "contracts",
  a11yStrict: "a11yStrict",
  securityStrict: "securityStrict",
  compliance: "compliance",
  agentic: "agentic",
  performance: "performance",
  all: "all",
}

/** Define a typed Screenproof rule usable by built-in packs and custom plugins. */
export const defineRule = <TOptions = Readonly<Record<string, unknown>>>(rule: ScreenproofRule<TOptions>): ScreenproofRule => ({
  ...rule,
  run: async (ctx, options) => await rule.run(ctx, options as TOptions),
})

/** Define a named Screenproof plugin containing declarative rules. */
export const definePlugin = (plugin: ScreenproofPlugin): ScreenproofPlugin => plugin

/** Define a typed `screenproof.config.*` configuration object. */
export const defineConfig = (config: ScreenproofConfig): ScreenproofConfig => config

const checkPropertyType = (value: unknown, prop: OptionPropertySchema): boolean => {
  if (prop.type === "array") return Array.isArray(value)
  if (prop.type === "object") return typeof value === "object" && value !== null && !Array.isArray(value)
  return typeof value === prop.type
}

const checkPropertyValue = (key: string, value: unknown, prop: OptionPropertySchema): string | undefined => {
  if (!checkPropertyType(value, prop)) return `option "${key}" expected ${prop.type}`
  if (prop.enum !== undefined && !prop.enum.includes(value as string | number | boolean)) return `option "${key}" must be one of ${prop.enum.join(", ")}`
  if (typeof value === "number" && !isNumberInBounds(value, prop.min !== undefined, prop.min ?? 0, prop.max !== undefined, prop.max ?? 0)) {
    return `option "${key}" value ${value} is out of bounds`
  }
  return undefined
}

/** Validate rule options against a zero-dependency JSON-Schema subset. */
export const validateRuleOptions = (schema: OptionSchema | undefined, options: Readonly<Record<string, unknown>>): readonly string[] => {
  if (schema === undefined) return []
  const errors: string[] = []
  const props = schema.properties ?? {}
  for (const [key, prop] of Object.entries(props)) {
    const present = Object.hasOwn(options, key) && options[key] !== undefined
    if (!satisfiesRequired(prop.required === true, present)) {
      errors.push(`missing required option "${key}"`)
      continue
    }
    if (!present) continue
    const msg = checkPropertyValue(key, options[key], prop)
    if (msg !== undefined) errors.push(msg)
  }
  for (const key of Object.keys(options)) {
    if (!allowsAdditionalProperty(Object.hasOwn(props, key), schema.additionalProperties === true)) errors.push(`unknown option "${key}"`)
  }
  return errors
}

/** Extract the severity component from a `RuleSetting` entry. */
export const ruleSettingSeverity = (entry: RuleSetting): RuleSeverity => (typeof entry === "string" ? entry : entry[0])

const unpackEntry = (entry: RuleSetting | undefined): { readonly severity?: RuleSeverity; readonly options: Readonly<Record<string, unknown>> } => {
  if (entry === undefined) return { options: {} }
  if (typeof entry === "string") return { severity: entry, options: {} }
  return { severity: entry[0], options: entry[1] }
}

export interface ResolvedRulePlan {
  readonly rule: ScreenproofRule
  readonly severity: RuleSeverity
  readonly options: Readonly<Record<string, unknown>>
}

const defaultPresetEnabled = (rule: ScreenproofRule, activePresets: ReadonlySet<PresetName>): boolean => {
  if (rule.pack) return isCatalogRuleInPresets({ id: rule.id, preset: rule.preset, pack: rule.pack }, activePresets)
  if (activePresets.has("all")) return true
  if (activePresets.has(rule.preset)) return true
  return rule.category === "correctness" && activePresets.has("recommended")
}

const normalizeGlobPath = (value: string): string => {
  let normalized = value.replaceAll("\\", "/")
  while (normalized.startsWith("./")) normalized = normalized.slice(2)
  return normalized
}

/** Collapse redundant consecutive double-star glob segments. */
export const collapseDoubleStars = (pattern: string): string => pattern.replace(/(?:\*\*\/)+/g, "**/").replace(/\*{3,}/g, "**")

const findMatchingBrace = (pattern: string, openIndex: number): number => {
  let depth = 0
  for (let i = openIndex; i < pattern.length; i += 1) {
    const ch = pattern[i]
    if (ch === "{") depth += 1
    else if (ch === "}") {
      depth -= 1
      if (depth === 0) return i
    }
  }
  return -1
}

const globToRegExp = (rawPattern: string): RegExp => {
  const pattern = collapseDoubleStars(normalizeGlobPath(rawPattern))
  let out = ""
  const openBraces: number[] = []
  for (let i = 0; i < pattern.length; i += 1) {
    const ch = pattern[i] ?? ""
    if (ch === "*") {
      if (pattern[i + 1] === "*") {
        const hasSlash = pattern[i + 2] === "/"
        out += hasSlash ? "(?:.*/)?" : ".*"
        i += hasSlash ? 2 : 1
      } else {
        out += "[^/]*"
      }
      continue
    }
    if (ch === "?") {
      out += "[^/]"
      continue
    }
    if (ch === "{" && findMatchingBrace(pattern, i) !== -1) {
      openBraces.push(1)
      out += "(?:"
      continue
    }
    if (ch === "," && openBraces.length > 0) {
      out += "|"
      continue
    }
    if (ch === "}" && openBraces.length > 0) {
      openBraces.pop()
      out += ")"
      continue
    }
    out += /[.+^${}()|[\]\\]/.test(ch) ? `\\${ch}` : ch
  }
  return new RegExp(`^${out}$`)
}

/** Zero-dependency glob matcher supporting `**`, `*`, `?`, `{a,b}`, `./` normalization, and forward slashes. */
export const matchGlob = (pattern: string, filePath: string): boolean => globToRegExp(pattern).test(normalizeGlobPath(filePath))

/** Resolve effective rule severities for a single file by applying matching `config.overrides` entries in order. */
export const resolveFileRuleSeverities = (
  config: ScreenproofConfig,
  filePath: string,
  base: ReadonlyMap<string, "off" | "warn" | "error">,
  builtInPlugins?: readonly ScreenproofPlugin[]
): Map<string, "off" | "warn" | "error"> => {
  const out = new Map<string, "off" | "warn" | "error">(base)
  const allPlugins = builtInPlugins !== undefined ? [...builtInPlugins, ...(config.plugins ?? [])] : undefined
  for (const override of config.overrides ?? []) {
    if (!override.files.some((pattern) => matchGlob(pattern, filePath))) continue
    if (override.extends !== undefined && allPlugins !== undefined) {
      const overridePresets = new Set<PresetName>(override.extends)
      for (const plugin of allPlugins) {
        for (const rule of plugin.rules) {
          if (defaultPresetEnabled(rule, overridePresets)) {
            out.set(rule.id, rule.defaultSeverity === "off" ? "error" : rule.defaultSeverity)
          }
        }
      }
    }
    for (const [ruleId, entry] of Object.entries(override.rules ?? {})) {
      out.set(ruleId, ruleSettingSeverity(entry))
    }
  }
  return out
}

/** Resolve active rules, effective severities, and options from config and plugin list. */
export const resolveConfigRules = (config: ScreenproofConfig, builtInPlugins: readonly ScreenproofPlugin[]): readonly ResolvedRulePlan[] => {
  const activePresets = new Set<PresetName>(config.extends ?? ["recommended"])
  const allPlugins = [...builtInPlugins, ...(config.plugins ?? [])]
  const out: ResolvedRulePlan[] = []
  for (const plugin of allPlugins) {
    for (const rule of plugin.rules) {
      const override = unpackEntry(config.rules?.[rule.id])
      const presetOn = defaultPresetEnabled(rule, activePresets)
      const severity: RuleSeverity = override.severity ?? (presetOn ? (rule.defaultSeverity === "off" ? "error" : rule.defaultSeverity) : "off")
      out.push({ rule, severity, options: override.options })
    }
  }
  return out
}
