import { pushCapNote } from "../standard/limits"
// Rule severity resolution, effective profile config, and git-diff file scoping helpers for `screenproof check`.
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import { loadScreenproofConfig } from "../config/load"
import { discoverPackagePlugins } from "../config/discover-plugins"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin, getFrameworkPlugins, type FrameworkPlugin } from "../frameworks/index"
import { resolveConfigRules, ruleSettingSeverity } from "../kernel/define"
import type { PresetName, ScreenproofConfig, ScreenproofPlugin } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { getStandardPlugins } from "../standard/index"
import type { ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
import { RULE_CATALOG } from "./catalog"
import type { ParsedCli } from "./cli-args"
import { readChart } from "./commands"
import { getGitChangedFiles, loadBaselineFingerprints, matchesRulePatterns } from "./commands-doctor"
import { parseFindingLocation, resolveFindingSeverities } from "../kernel/severity"
import type { ProjectFeatures } from "./fs-scan"
import { isCatalogRuleInPresets } from "./presets-map"

export const JSX_AUDIT_CODES = new Set([
  "non-control-click",
  "dangerous-html",
  "javascript-url",
  "branch-budget",
  "dead-component",
  "forbidden-import",
  "leaked-secret",
  "inline-script",
  "missing-csp",
])

export const DEEP_RULES = ["deep/react", "deep/security", "deep/concurrency", "deep/systems", "deep/jank"] as const

export const buildRuleSeverityMap = (config: ScreenproofConfig): Map<string, "off" | "warn" | "error"> => {
  const activePresets = new Set<PresetName>(config.extends ?? ["recommended"])
  const map = new Map<string, "off" | "warn" | "error">()
  for (const entry of RULE_CATALOG) {
    const enabled = isCatalogRuleInPresets(entry, activePresets)
    map.set(entry.id, enabled ? (entry.defaultSeverity === "off" ? "error" : entry.defaultSeverity) : "off")
  }
  for (const plan of resolveConfigRules(config, getStandardPlugins())) map.set(plan.rule.id, plan.severity)
  for (const [id, entry] of Object.entries(config.rules ?? {})) map.set(id, ruleSettingSeverity(entry))
  return map
}

export const applyConfigSeverities = (
  items: readonly ReceiptFinding[],
  config: ScreenproofConfig,
  baseSeverities: ReadonlyMap<string, "off" | "warn" | "error">
): ReceiptFinding[] => resolveFindingSeverities(items, config, getStandardPlugins(), baseSeverities)

export const resolveEffectiveConfig = (loadedConfig: ScreenproofConfig, profile: ParsedCli["profile"]): ScreenproofConfig => {
  const baseExtends: readonly PresetName[] = loadedConfig.extends ?? ["recommended"]
  if (profile === "all") return { ...loadedConfig, extends: ["all"] }
  if (profile === "strict") return { ...loadedConfig, extends: [...new Set<PresetName>([...baseExtends, "strict"])] }
  return { ...loadedConfig, extends: baseExtends }
}

export type ScopedFilesResult = { readonly ok: true; readonly onlyFiles?: ReadonlySet<string>; readonly label?: string } | { readonly ok: false; readonly error: string }

export const scopeFiles = (cli: ParsedCli, rootDir: string): ScopedFilesResult => {
  const target: readonly ["staged" | "changed" | { readonly since: string }, string] | undefined = cli.staged
    ? ["staged", "--staged"]
    : cli.changed
      ? ["changed", "--changed"]
      : cli.since !== undefined
        ? [{ since: cli.since }, `--since ${cli.since}`]
        : undefined
  if (target === undefined) return { ok: true }
  const [mode, label] = target
  const files = getGitChangedFiles(rootDir, mode)
  return files !== undefined ? { ok: true, onlyFiles: files, label } : { ok: false, error: `Failed to resolve ${label} files via git diff.\n` }
}

type LoadedCfg = Awaited<ReturnType<typeof loadScreenproofConfig>>

type CheckInputsResult =
  | { readonly ok: true; readonly loaded: LoadedCfg; readonly chart?: Statechart; readonly baselineSet?: ReadonlySet<string> }
  | { readonly ok: false; readonly error: string }

export const loadCheckInputs = async (cli: ParsedCli, configSearchDir: string): Promise<CheckInputsResult> => {
  const explicitConfigAbs = cli.config !== undefined ? resolve(process.cwd(), cli.config) : undefined
  if (!cli.noConfig && explicitConfigAbs !== undefined && !existsSync(explicitConfigAbs)) {
    return { ok: false, error: `Config file not found: ${cli.config}\n` }
  }
  let loaded: LoadedCfg
  try {
    loaded = await loadScreenproofConfig(configSearchDir, { ...(explicitConfigAbs !== undefined ? { configPath: explicitConfigAbs } : {}), noConfig: cli.noConfig })
    if (!cli.noConfig && explicitConfigAbs === undefined && loaded.path === undefined && configSearchDir !== process.cwd()) {
      loaded = await loadScreenproofConfig(process.cwd(), { noConfig: false })
    }
  } catch (err: unknown) {
    return { ok: false, error: `Config error: ${err instanceof Error ? err.message : String(err)}\n` }
  }
  let chart: Statechart | undefined
  if (cli.statechart !== undefined) {
    try {
      chart = readChart(cli.statechart)
    } catch (err: unknown) {
      return { ok: false, error: `${err instanceof Error ? err.message : String(err)}\n` }
    }
  }
  let baselineSet: ReadonlySet<string> | undefined
  if (cli.baseline !== undefined) {
    try {
      baselineSet = loadBaselineFingerprints(cli.baseline)
    } catch (err: unknown) {
      return { ok: false, error: `${err instanceof Error ? err.message : String(err)}\n` }
    }
  }
  return { ok: true, loaded, ...(chart !== undefined ? { chart } : {}), ...(baselineSet !== undefined ? { baselineSet } : {}) }
}

const pushLoadedConfigNote = (trustBoundary: TrustBoundaryItem[], loaded: LoadedCfg, rootDir: string, profile: ParsedCli["profile"]): void => {
  if (loaded.path === undefined) return
  const rel = loaded.path.replace(rootDir, "").replace(/^[/\\]/, "")
  trustBoundary.push({
    surface: "Loaded configuration",
    reason: `Using ${rel.length > 0 ? rel : loaded.path} (profile=${profile}).`,
    mitigation: "Pass --no-config to run recommended defaults only.",
  })
}

const pushConfigNotes = (trustBoundary: TrustBoundaryItem[], loaded: LoadedCfg, rootDir: string, profile: ParsedCli["profile"]): void => {
  pushLoadedConfigNote(trustBoundary, loaded, rootDir, profile)
  loaded.warnings.forEach((w) => process.stderr.write(`Config warning: ${w}\n`))
  if (loaded.warnings.length > 0)
    trustBoundary.push({ surface: "Configuration warnings", reason: loaded.warnings.join("; "), mitigation: "Fix unknown or deprecated keys in screenproof.config.*." })
}

const pushSkipAndScopeNotes = (cli: ParsedCli, onlyFiles: ReadonlySet<string> | undefined, scopeLabel: string | undefined, trustBoundary: TrustBoundaryItem[]): void => {
  if (cli.skip.size > 0)
    trustBoundary.push({
      surface: "Skipped check steps",
      reason: `Skipped: ${[...cli.skip].sort().join(", ")}.`,
      mitigation: "Run without --skip / --no-* for full single-pass verification.",
    })
  if (onlyFiles !== undefined && scopeLabel !== undefined)
    trustBoundary.push({
      surface: `Incremental ${scopeLabel} filter`,
      reason: `Scoped checks to ${onlyFiles.size} changed file(s).`,
      mitigation: "Run without --changed/--staged/--since for full-repository verification.",
    })
}

const isCapKind = (capHit: "max-files" | "max-duration" | "cancelled" | undefined): capHit is "max-files" | "max-duration" => capHit === "max-files" || capHit === "max-duration"

export const resolveProjectMode = (cli: ParsedCli, config: ScreenproofConfig, features: ProjectFeatures): "app" | "library" => {
  if (cli.library) return "library"
  if (config.mode === "app" || config.mode === "library") return config.mode
  return features.isLibrary === true ? "library" : "app"
}

const APP_ROOT_ROUTE_CODES = new Set(["app-root-route", "route/missing-root"])

const isExportedComponentFile = (rootDir: string, location: string): boolean => {
  const abs = resolve(rootDir, parseFindingLocation(location).file)
  if (!existsSync(abs)) return false
  try {
    return /\bexport\s+(?:default|function|const|class|let|var|\{)/.test(readFileSync(abs, "utf8"))
  } catch {
    return false
  }
}

const shouldSuppressInLibraryMode = (finding: ReceiptFinding, rootDir: string): boolean => {
  if (APP_ROOT_ROUTE_CODES.has(finding.code)) return true
  if (finding.code === "dead-component") return isExportedComponentFile(rootDir, finding.location)
  return finding.code === "core/routing" && /app[- ]root|no entry/i.test(finding.message)
}

/** Suppress app-entry-only diagnostics when running in library mode. */
export const suppressLibraryFindings = (
  items: readonly ReceiptFinding[],
  mode: "app" | "library",
  rootDir: string
): { readonly kept: ReceiptFinding[]; readonly suppressed: number } => {
  if (mode !== "library") return { kept: [...items], suppressed: 0 }
  const kept = items.filter((f) => !shouldSuppressInLibraryMode(f, rootDir))
  return { kept, suppressed: items.length - kept.length }
}

/** Append cap findings plus skip, incremental-scope, and configuration notices to a check receipt. */
export const appendCheckMetadata = (
  cli: ParsedCli,
  target: string,
  rootDir: string,
  fileCount: number,
  capHit: "max-files" | "max-duration" | "cancelled" | undefined,
  didTimeout: boolean,
  loaded: LoadedCfg,
  onlyFiles: ReadonlySet<string> | undefined,
  scopeLabel: string | undefined,
  findings: ReceiptFinding[],
  trustBoundary: TrustBoundaryItem[]
): void => {
  if (didTimeout) pushCapNote(findings, "max-duration", target, fileCount)
  else if (isCapKind(capHit)) pushCapNote(findings, capHit, target, fileCount)
  pushSkipAndScopeNotes(cli, onlyFiles, scopeLabel, trustBoundary)
  pushConfigNotes(trustBoundary, loaded, rootDir, cli.profile)
}

/** Discover package plugins and register configured/discovered framework plugins for the current check run. */
export const activateDiscoveredPlugins = async (
  rootDir: string,
  config: ScreenproofConfig
): Promise<{
  readonly config: ScreenproofConfig
  readonly warnings: readonly string[]
  readonly hasCustomFrameworkPlugins: boolean
  readonly cleanup: () => void
}> => {
  const res = await discoverPackagePlugins(rootDir, { enabled: config.autoDiscoverPlugins !== false })
  const registered = new Map<string, { prior: FrameworkPlugin | undefined; active: FrameworkPlugin }>()
  for (const fp of [...((config.frameworkPlugins ?? []) as readonly FrameworkPlugin[]), ...res.frameworkPlugins]) {
    const seen = registered.get(fp.id)
    registered.set(fp.id, { prior: seen ? seen.prior : getFrameworkPlugin(fp.id), active: fp })
    registerFrameworkPlugin(fp)
  }
  const mergedPlugins: readonly ScreenproofPlugin[] = [...(config.plugins ?? []), ...res.plugins]
  const nextConfig = res.plugins.length > 0 ? { ...config, plugins: mergedPlugins } : config
  return {
    config: nextConfig,
    warnings: res.warnings,
    hasCustomFrameworkPlugins: registered.size > 0,
    cleanup: () => {
      for (const [id, { prior, active }] of registered) {
        if (getFrameworkPlugin(id) !== active) continue
        if (prior) registerFrameworkPlugin(prior)
        else unregisterFrameworkPlugin(id)
      }
      registered.clear()
    },
  }
}

const expandRulePatterns = (patterns: readonly string[]): string[] =>
  patterns.flatMap((p) =>
    p
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean)
  )

export type RuleSelectionResult =
  | {
      readonly ok: true
      readonly active: boolean
      readonly selectedRuleIds: ReadonlySet<string>
      readonly skipOverrides: {
        readonly static: boolean
        readonly deep: boolean
        readonly extract: boolean
        readonly fuzz: boolean
        readonly prove: boolean
        readonly plugins: boolean
      }
    }
  | { readonly ok: false; readonly error: string }

/** Validate `--rule` patterns against catalog, built-in/discovered plugins, and registered framework plugins, and compute phase skip flags. */
export const resolveRuleSelection = (patterns: readonly string[], config: ScreenproofConfig): RuleSelectionResult => {
  const expanded = expandRulePatterns(patterns)
  if (expanded.length === 0) {
    return {
      ok: true,
      active: false,
      selectedRuleIds: new Set(),
      skipOverrides: { static: false, deep: false, extract: false, fuzz: false, prove: false, plugins: false },
    }
  }
  const knownIds = new Set<string>(RULE_CATALOG.map((r) => r.id))
  const pluginIds = new Set<string>()
  for (const p of [...ALL_BUILTIN_PLUGINS, ...(config.plugins ?? [])]) {
    for (const r of p.rules) {
      knownIds.add(r.id)
      pluginIds.add(r.id)
    }
  }
  const fwDeepIds = new Set<string>()
  const extractIds = new Set(getStandardPlugins().flatMap((plugin) => plugin.rules.flatMap((r) => (r.analysis?.phase === "extract" ? [r.id] : []))))
  for (const fp of getFrameworkPlugins()) {
    for (const r of fp.rules) {
      knownIds.add(r.id)
      if (fp.phase === "deep") fwDeepIds.add(r.id)
      else extractIds.add(r.id)
    }
  }
  const unknown = expanded.filter((pat) => ![...knownIds].some((id) => matchesRulePatterns(id, [pat])))
  if (unknown.length > 0) {
    return { ok: false, error: `Unknown --rule pattern(s): ${unknown.join(", ")}. Run \`screenproof rules\` to list valid rule IDs.` }
  }
  const selectedRuleIds = new Set([...knownIds].filter((id) => matchesRulePatterns(id, expanded)))
  const anySelected = (pred: (id: string) => boolean): boolean => [...selectedRuleIds].some(pred)
  return {
    ok: true,
    active: true,
    selectedRuleIds,
    skipOverrides: {
      static: !anySelected((id) => JSX_AUDIT_CODES.has(id) || id === "jsx-audit" || id === "core/parse-error"),
      deep: !anySelected((id) => DEEP_RULES.some((p) => id === p || id.startsWith(`${p}/`)) || fwDeepIds.has(id)),
      extract: !anySelected((id) => extractIds.has(id)),
      fuzz: !anySelected((id) => id.startsWith("fuzz/")),
      prove: !anySelected((id) => id.startsWith("prove/") || id.startsWith("ts/contract-")),
      plugins: !anySelected((id) => pluginIds.has(id)),
    },
  }
}

export interface SkipFlags {
  readonly smt: boolean
  readonly static: boolean
  readonly formal: boolean
  readonly extract: boolean
  readonly deep: boolean
  readonly prove: boolean
  readonly fuzz: boolean
  readonly plugins: boolean
  readonly crawlUrl: string | undefined
}

export const resolveSkipFlags = (cli: ParsedCli): SkipFlags => {
  const smt = cli.profile === "fast" || cli.skip.has("smt")
  return {
    smt,
    static: cli.skip.has("static"),
    formal: cli.skip.has("formal"),
    extract: cli.skip.has("extract"),
    deep: smt || cli.skip.has("deep"),
    prove: smt || cli.skip.has("prove"),
    fuzz: cli.skip.has("fuzz"),
    plugins: cli.skip.has("plugins"),
    crawlUrl: cli.skip.has("crawl") ? undefined : cli.crawl,
  }
}
