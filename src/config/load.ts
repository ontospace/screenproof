// Config loader supporting JSONC, .mjs, and .ts/.mts/.cts with relative imports and schema validation.
import { existsSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import type { PresetName, ScreenproofConfig } from "../kernel/types"

const CONFIG_FILES = [
  "screenproof.config.json",
  "screenproof.config.jsonc",
  "screenproof.config.mjs",
  "screenproof.config.ts",
  "screenproof.config.mts",
  "screenproof.config.cts",
] as const

const VALID_TOP_LEVEL_KEYS = [
  "$schema",
  "schemaVersion",
  "mode",
  "autoDiscoverPlugins",
  "extends",
  "plugins",
  "frameworkPlugins",
  "rules",
  "overrides",
  "ignore",
  "engines",
  "authFunctions",
] as const
const VALID_PRESETS: readonly PresetName[] = [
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
const VALID_ENGINE_KEYS = ["smtTimeoutMs", "maxStates", "maxZones", "concurrency", "browserEngine"] as const

const isValidSeverity = (value: string): boolean => {
  //@ ensures \result == (value == "off" || value == "warn" || value == "error")
  return value === "off" || value === "warn" || value === "error"
}

const isValidBrowserEngine = (value: string): boolean => {
  //@ ensures \result == (value == "auto" || value == "blood" || value == "chromium" || value == "off")
  return value === "auto" || value === "blood" || value === "chromium" || value === "off"
}

const isValidPresetName = (value: string): boolean => {
  //@ ensures \result == (value == "recommended" || value == "strict" || value == "backend" || value == "frontend" || value == "contracts" || value == "a11yStrict" || value == "securityStrict" || value == "compliance" || value == "agentic" || value == "performance" || value == "all")
  return (
    value === "recommended" ||
    value === "strict" ||
    value === "backend" ||
    value === "frontend" ||
    value === "contracts" ||
    value === "a11yStrict" ||
    value === "securityStrict" ||
    value === "compliance" ||
    value === "agentic" ||
    value === "performance" ||
    value === "all"
  )
}

const isValidRuleTupleLength = (len: number): boolean => {
  //@ requires len >= 0 && len <= 9007199254740991
  //@ ensures \result == (len >= 1 && len <= 2)
  return len >= 1 && len <= 2
}

const isCloserSuggestion = (dist: number, bestDist: number): boolean => {
  //@ requires dist >= 0 && dist <= 9007199254740991 && bestDist >= 0 && bestDist <= 9007199254740991
  //@ ensures \result == (dist < bestDist)
  return dist < bestDist
}

const clampTextOffset = (offset: number, length: number): number => {
  //@ requires length >= 0 && length <= 9007199254740991
  //@ ensures \result >= 0 && \result <= length
  if (!(offset > 0)) return 0
  if (offset >= length) return length
  return offset
}

export interface LoadedConfig {
  readonly path: string | undefined
  readonly config: ScreenproofConfig
  readonly warnings: readonly string[]
}

export interface LoadConfigOptions {
  readonly configPath?: string
  readonly noConfig?: boolean
  readonly knownRuleIds?: ReadonlySet<string> | readonly string[]
}

const isPlainObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value)

const levenshtein = (a: string, b: string): number => {
  const m = a.length
  const n = b.length
  const dp: number[] = Array.from({ length: n + 1 }, (_, i) => i)
  for (let i = 1; i <= m; i += 1) {
    let prev = dp[0] ?? 0
    dp[0] = i
    for (let j = 1; j <= n; j += 1) {
      const temp = dp[j] ?? 0
      const cost = a[i - 1] === b[j - 1] ? 0 : 1
      dp[j] = Math.min((dp[j] ?? 0) + 1, (dp[j - 1] ?? 0) + 1, prev + cost)
      prev = temp
    }
  }
  return dp[n] ?? m + n
}

const DEFAULT_SUGGESTION_MAX_DIST = 4

const suggestClosest = (input: string, candidates: readonly string[]): string | undefined => {
  let best: string | undefined
  let bestDist = DEFAULT_SUGGESTION_MAX_DIST
  for (const candidate of candidates) {
    const dist = levenshtein(input, candidate)
    if (isCloserSuggestion(dist, bestDist)) {
      bestDist = dist
      best = candidate
    }
  }
  return best
}

const formatUnknownSuggestion = (label: string, key: string, candidates: readonly string[], prefix: string): string => {
  const hint = suggestClosest(key, candidates)
  return hint !== undefined ? `${prefix}Unknown ${label} "${key}" (did you mean "${hint}"?).` : `${prefix}Unknown ${label} "${key}".`
}

/** Strip `//` line comments, `/* *\/` block comments, and trailing commas outside JSON string literals. */
export const stripJsonc = (source: string): string => {
  let out = ""
  let i = 0
  let inString = false
  while (i < source.length) {
    const ch = source[i] ?? ""
    const next = source.charAt(i + 1)
    if (inString) {
      out += ch
      if (ch === "\\" && i + 1 < source.length) {
        out += next
        i += 2
        continue
      }
      if (ch === '"') inString = false
      i += 1
      continue
    }
    if (ch === '"') {
      inString = true
      out += ch
      i += 1
      continue
    }
    if (ch === "/" && next === "/") {
      i += 2
      while (i < source.length && source[i] !== "\n") i += 1
      continue
    }
    if (ch === "/" && next === "*") {
      i += 2
      while (i < source.length && !(source[i] === "*" && source[i + 1] === "/")) {
        if (source[i] === "\n") out += "\n"
        i += 1
      }
      i += 2
      continue
    }
    out += ch
    i += 1
  }
  let cleaned = ""
  inString = false
  for (let j = 0; j < out.length; j += 1) {
    const ch = out[j] ?? ""
    if (inString) {
      cleaned += ch
      if (ch === "\\" && j + 1 < out.length) {
        cleaned += out[j + 1] ?? ""
        j += 1
        continue
      }
      if (ch === '"') inString = false
      continue
    }
    if (ch === '"') {
      inString = true
      cleaned += ch
      continue
    }
    if (ch === ",") {
      let k = j + 1
      while (k < out.length && /\s/.test(out[k] ?? "")) k += 1
      if (out[k] === "}" || out[k] === "]") continue
    }
    cleaned += ch
  }
  return cleaned
}

const lineColumnAt = (text: string, offset: number): { readonly line: number; readonly column: number } => {
  let line = 1
  let column = 1
  const end = clampTextOffset(offset, text.length)
  for (let i = 0; i < end; i += 1) {
    if (text[i] === "\n") {
      line += 1
      column = 1
    } else {
      column += 1
    }
  }
  return { line, column }
}

const parseJsoncFile = (filePath: string): unknown => {
  const raw = readFileSync(filePath, "utf8")
  const stripped = stripJsonc(raw)
  try {
    return JSON.parse(stripped) as unknown
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err)
    const posMatch = /\bposition\s+(\d+)\b/i.exec(msg)
    const loc = posMatch !== null ? lineColumnAt(stripped, Number(posMatch[1])) : undefined
    const where = loc !== undefined ? `${filePath}:${loc.line}:${loc.column}` : filePath
    throw new Error(`Invalid JSON/JSONC in ${where}: ${msg}`)
  }
}

const validateRulesMap = (rules: unknown, scope: string, knownRules: readonly string[] | undefined, prefix: string, warnings: string[]): void => {
  if (!isPlainObject(rules)) {
    warnings.push(`${prefix}${scope} must be an object mapping rule IDs to severities.`)
    return
  }
  for (const [ruleId, entry] of Object.entries(rules)) {
    if (knownRules !== undefined && !knownRules.includes(ruleId)) {
      warnings.push(formatUnknownSuggestion(`rule ID in ${scope}`, ruleId, knownRules, prefix))
    }
    if (typeof entry === "string") {
      if (!isValidSeverity(entry)) {
        warnings.push(`${prefix}Invalid severity "${entry}" for rule "${ruleId}" in ${scope} (expected "off", "warn", or "error").`)
      }
      continue
    }
    if (Array.isArray(entry) && isValidRuleTupleLength(entry.length)) {
      const sev = entry[0]
      if (typeof sev !== "string" || !isValidSeverity(sev)) {
        warnings.push(`${prefix}Invalid severity "${String(sev)}" for rule "${ruleId}" in ${scope} (expected "off", "warn", or "error").`)
      }
      if (entry.length === 2 && !isPlainObject(entry[1])) {
        warnings.push(`${prefix}Options for rule "${ruleId}" in ${scope} must be a plain object.`)
      }
      continue
    }
    warnings.push(`${prefix}Invalid rule setting for "${ruleId}" in ${scope} (expected "off" | "warn" | "error" or [severity, options]).`)
  }
}

const validateExtendsList = (value: unknown, scope: string, prefix: string, warnings: string[]): void => {
  if (!Array.isArray(value)) {
    warnings.push(`${prefix}${scope} must be an array of preset names.`)
    return
  }
  for (const item of value) {
    if (typeof item !== "string" || !isValidPresetName(item)) {
      warnings.push(formatUnknownSuggestion(`preset in ${scope}`, String(item), VALID_PRESETS, prefix))
    }
  }
}

/** Validate a loaded Screenproof config object and return structured warning messages. */
export const validateScreenproofConfig = (
  raw: unknown,
  options: { readonly filePath?: string; readonly knownRuleIds?: ReadonlySet<string> | readonly string[] } = {}
): { readonly config: ScreenproofConfig; readonly warnings: readonly string[] } => {
  const prefix = options.filePath !== undefined ? `${options.filePath}: ` : ""
  if (!isPlainObject(raw)) {
    throw new Error(`${prefix}Screenproof config must export a plain object.`)
  }
  const warnings: string[] = []
  const knownRules = options.knownRuleIds !== undefined ? [...options.knownRuleIds] : undefined
  for (const key of Object.keys(raw)) {
    if (!(VALID_TOP_LEVEL_KEYS as readonly string[]).includes(key)) {
      warnings.push(formatUnknownSuggestion("config key", key, VALID_TOP_LEVEL_KEYS, prefix))
    }
  }
  if (raw.extends !== undefined) validateExtendsList(raw.extends, "extends", prefix, warnings)
  if (raw.rules !== undefined) validateRulesMap(raw.rules, "rules", knownRules, prefix, warnings)
  if (raw.ignore !== undefined && (!Array.isArray(raw.ignore) || !raw.ignore.every((item) => typeof item === "string"))) {
    warnings.push(`${prefix}ignore must be an array of glob strings.`)
  }
  if (raw.authFunctions !== undefined && (!Array.isArray(raw.authFunctions) || !raw.authFunctions.every((item) => typeof item === "string"))) {
    warnings.push(`${prefix}authFunctions must be an array of function name strings.`)
  }
  if (raw.overrides !== undefined) {
    if (!Array.isArray(raw.overrides)) {
      warnings.push(`${prefix}overrides must be an array of override objects.`)
    } else {
      raw.overrides.forEach((entry, idx) => {
        if (!isPlainObject(entry) || !Array.isArray(entry.files) || !entry.files.every((f) => typeof f === "string")) {
          warnings.push(`${prefix}overrides[${idx}] must be an object with a string[] "files" property.`)
          return
        }
        if (entry.extends !== undefined) validateExtendsList(entry.extends, `overrides[${idx}].extends`, prefix, warnings)
        if (entry.rules !== undefined) validateRulesMap(entry.rules, `overrides[${idx}].rules`, knownRules, prefix, warnings)
      })
    }
  }
  if (raw.engines !== undefined) {
    if (!isPlainObject(raw.engines)) {
      warnings.push(`${prefix}engines must be a plain object.`)
    } else {
      for (const key of Object.keys(raw.engines)) {
        if (!(VALID_ENGINE_KEYS as readonly string[]).includes(key)) {
          warnings.push(formatUnknownSuggestion("engine option", key, VALID_ENGINE_KEYS, prefix))
        }
      }
      if (raw.engines.browserEngine !== undefined && !isValidBrowserEngine(String(raw.engines.browserEngine))) {
        warnings.push(`${prefix}Invalid engines.browserEngine "${String(raw.engines.browserEngine)}" (expected "auto", "blood", "chromium", or "off").`)
      }
    }
  }
  return { config: raw as ScreenproofConfig, warnings }
}

const isBunRuntime = (): boolean => typeof globalThis !== "undefined" && "Bun" in globalThis

const loadTsViaTempFile = async (absPath: string): Promise<unknown> => {
  const tsMod = await import("typescript")
  const source = readFileSync(absPath, "utf8")
  const transpiled = tsMod.transpileModule(source, {
    fileName: absPath,
    compilerOptions: { module: tsMod.ModuleKind.ESNext, target: tsMod.ScriptTarget.ES2022 },
  })
  const tmpPath = join(dirname(absPath), `.screenproof-cfg-${process.pid}-${Date.now()}-${Math.random().toString(36).slice(2, 8)}.mjs`)
  writeFileSync(tmpPath, transpiled.outputText, "utf8")
  try {
    const mod = (await import(pathToFileURL(tmpPath).href)) as { default?: unknown }
    return mod.default ?? {}
  } finally {
    rmSync(tmpPath, { force: true })
  }
}

const loadScriptConfig = async (target: string): Promise<unknown> => {
  const isTsConfig = /\.(?:ts|mts|cts)$/.test(target)
  const importTarget = async (): Promise<unknown> => {
    const mod = (await import(pathToFileURL(target).href)) as { default?: unknown }
    return mod.default ?? {}
  }
  if (isBunRuntime() || !isTsConfig) return importTarget()
  try {
    return await importTarget()
  } catch (err: unknown) {
    const code = (err as { code?: string })?.code
    if (code === "ERR_UNKNOWN_FILE_EXTENSION") {
      try {
        return await loadTsViaTempFile(target)
      } catch (transpileErr: unknown) {
        const detail = transpileErr instanceof Error ? transpileErr.message : String(transpileErr)
        throw new Error(`Cannot load TypeScript config ${target}: ${detail}. Use Bun, Node >= 22.18.0, install optional "typescript", or use screenproof.config.json.`)
      }
    }
    throw err
  }
}

/** Load `screenproof.config.{json,jsonc,mjs,ts,mts,cts}` from `rootDir` or return defaults under `noConfig`. */
export const loadScreenproofConfig = async (rootDir: string, options: LoadConfigOptions = {}): Promise<LoadedConfig> => {
  if (options.noConfig === true) return { path: undefined, config: { extends: ["recommended"] }, warnings: [] }
  const target = options.configPath ? resolve(rootDir, options.configPath) : CONFIG_FILES.map((f) => join(rootDir, f)).find((p) => existsSync(p))
  if (target === undefined || !existsSync(target)) return { path: undefined, config: { extends: ["recommended"] }, warnings: [] }
  const raw = /\.(?:json|jsonc)$/.test(target) ? parseJsoncFile(target) : await loadScriptConfig(target)
  const validated = validateScreenproofConfig(raw, {
    filePath: target,
    ...(options.knownRuleIds !== undefined ? { knownRuleIds: options.knownRuleIds } : {}),
  })
  return { path: target, config: validated.config, warnings: validated.warnings }
}
