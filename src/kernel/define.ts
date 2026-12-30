// lemmascript-exempt(io-adapter): Declarative plugin, rule, config, preset builders and zero-dep option validation.
import { allowsAdditionalProperty, isNumberInBounds, satisfiesRequired } from "./options-rules"
import type { OptionPropertySchema, OptionSchema, PresetName, RuleEntry, RuleSeverity, ScreenproofConfig, ScreenproofPlugin, ScreenproofRule } from "./types"

/** Preset identifiers recognized by `screenproof.config.*` and `--profile`. */
export const presets: { readonly [K in PresetName]: K } = {
  recommended: "recommended",
  a11yStrict: "a11yStrict",
  securityStrict: "securityStrict",
  compliance: "compliance",
  agentic: "agentic",
  performance: "performance",
  all: "all",
}

/** Define a typed Screenproof rule usable by built-in packs and custom plugins. */
export const defineRule = <TOptions = Readonly<Record<string, unknown>>>(rule: ScreenproofRule<TOptions>): ScreenproofRule =>
  rule as unknown as ScreenproofRule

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

const unpackEntry = (entry: RuleEntry | undefined): { readonly severity?: RuleSeverity; readonly options: Readonly<Record<string, unknown>> } => {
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
  if (activePresets.has("all")) return true
  if (activePresets.has(rule.preset)) return true
  return rule.category === "correctness" && activePresets.has("recommended")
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
