// Rule severity resolution, effective profile config, and git-diff file scoping helpers for `screenproof check`.
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import { loadScreenproofConfig } from "../config/load"
import { discoverPackagePlugins } from "../config/discover-plugins"
import { registerFrameworkPlugin, unregisterFrameworkPlugin, type FrameworkPlugin } from "../frameworks/index"
import { resolveConfigRules, resolveFileRuleSeverities, ruleSettingSeverity } from "../kernel/define"
import type { PresetName, ScreenproofConfig, ScreenproofPlugin } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import type { ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
import { RULE_CATALOG } from "./catalog"
import type { ParsedCli } from "./cli-args"
import { readJsonFile } from "./commands"
import { getGitChangedFiles, loadBaselineFingerprints } from "./commands-doctor"
import { parseFindingLocation } from "./format"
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
  for (const plan of resolveConfigRules(config, ALL_BUILTIN_PLUGINS)) map.set(plan.rule.id, plan.severity)
  for (const [id, entry] of Object.entries(config.rules ?? {})) map.set(id, ruleSettingSeverity(entry))
  return map
}

export const applyConfigSeverities = (
  items: readonly ReceiptFinding[],
  config: ScreenproofConfig,
  baseSeverities: ReadonlyMap<string, "off" | "warn" | "error">
): ReceiptFinding[] => {
  const out: ReceiptFinding[] = []
  const explicitBase = new Map<string, "off" | "warn" | "error">()
  for (const [id, entry] of Object.entries(config.rules ?? {})) explicitBase.set(id, ruleSettingSeverity(entry))
  const fileBaseCache = new Map<string, Map<string, "off" | "warn" | "error">>()
  const fileExplicitCache = new Map<string, Map<string, "off" | "warn" | "error">>()
  const getCached = (cache: Map<string, Map<string, "off" | "warn" | "error">>, filePath: string, base: ReadonlyMap<string, "off" | "warn" | "error">) => {
    let resolved = cache.get(filePath)
    if (resolved === undefined) {
      resolved = resolveFileRuleSeverities(config, filePath, base, ALL_BUILTIN_PLUGINS)
      cache.set(filePath, resolved)
    }
    return resolved
  }
  for (const f of items) {
    const filePath = parseFindingLocation(f.location).file
    const sev = getCached(fileBaseCache, filePath, baseSeverities).get(f.code)
    if (sev === "off") continue
    if (sev === "warn" && f.severity === "error") {
      out.push({ ...f, severity: "warning" })
      continue
    }
    if (getCached(fileExplicitCache, filePath, explicitBase).get(f.code) === "error" && f.severity === "warning") {
      out.push({ ...f, severity: "error" })
      continue
    }
    out.push(f)
  }
  return out
}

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
      chart = readJsonFile<Statechart>(cli.statechart)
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

const pushCapNote = (findings: ReceiptFinding[], capKind: "max-files" | "max-duration", target: string, fileCount: number): void => {
  findings.push({
    severity: "inconclusive",
    code: `cap/${capKind}`,
    location: target,
    message: `Scan stopped early after hitting --${capKind} cap (${fileCount} file(s) scanned).`,
  })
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
): Promise<{ readonly config: ScreenproofConfig; readonly warnings: readonly string[]; readonly cleanup: () => void }> => {
  const res = await discoverPackagePlugins(rootDir, { enabled: config.autoDiscoverPlugins !== false })
  const registeredIds: string[] = []
  for (const fp of [...((config.frameworkPlugins ?? []) as readonly FrameworkPlugin[]), ...res.frameworkPlugins]) {
    registerFrameworkPlugin(fp)
    registeredIds.push(fp.id)
  }
  const mergedPlugins: readonly ScreenproofPlugin[] = [...(config.plugins ?? []), ...res.plugins]
  const nextConfig = res.plugins.length > 0 ? { ...config, plugins: mergedPlugins } : config
  return { config: nextConfig, warnings: res.warnings, cleanup: () => registeredIds.forEach((id) => unregisterFrameworkPlugin(id)) }
}
