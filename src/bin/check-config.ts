// lemmascript-exempt(io-adapter): Rule severity resolution, effective profile config, and git-diff file scoping helpers for `screenproof check`.
import { existsSync } from "node:fs"
import { resolve } from "node:path"
import { loadScreenproofConfig } from "../config/load"
import { resolveConfigRules, resolveFileRuleSeverities } from "../kernel/define"
import type { PresetName, ScreenproofConfig } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import type { ReceiptFinding } from "../receipt"
import type { Statechart } from "../statechart/types"
import type { ParsedCli } from "./cli-args"
import { readJsonFile } from "./commands"
import { getGitChangedFiles, loadBaselineFingerprints } from "./commands-doctor"
import { parseFindingLocation } from "./format"

const EMPTY_SEVERITIES: ReadonlyMap<string, "off" | "warn" | "error"> = new Map()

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
  const map = new Map<string, "off" | "warn" | "error">()
  for (const plan of resolveConfigRules(config, ALL_BUILTIN_PLUGINS)) map.set(plan.rule.id, plan.severity)
  for (const [id, entry] of Object.entries(config.rules ?? {})) map.set(id, typeof entry === "string" ? entry : entry[0])
  return map
}

export const applyConfigSeverities = (
  items: readonly ReceiptFinding[],
  config: ScreenproofConfig,
  baseSeverities: ReadonlyMap<string, "off" | "warn" | "error">
): ReceiptFinding[] => {
  const out: ReceiptFinding[] = []
  for (const f of items) {
    const filePath = parseFindingLocation(f.location).file
    const sev = resolveFileRuleSeverities(config, filePath, baseSeverities).get(f.code)
    if (sev === "off") continue
    if (sev === "warn" && f.severity === "error") {
      out.push({ ...f, severity: "warning" })
      continue
    }
    if (resolveFileRuleSeverities(config, filePath, EMPTY_SEVERITIES).get(f.code) === "error" && f.severity === "warning") {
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
  if (profile === "strict") return { ...loadedConfig, extends: [...new Set<PresetName>([...baseExtends, "a11yStrict", "securityStrict"])] }
  return { ...loadedConfig, extends: baseExtends }
}

export const scopeFiles = (cli: ParsedCli, rootDir: string): { readonly onlyFiles?: ReadonlySet<string>; readonly label?: string } => {
  if (cli.staged) return { onlyFiles: getGitChangedFiles(rootDir, "staged"), label: "--staged" }
  if (cli.changed) return { onlyFiles: getGitChangedFiles(rootDir, "changed"), label: "--changed" }
  if (cli.since !== undefined) return { onlyFiles: getGitChangedFiles(rootDir, { since: cli.since }), label: `--since ${cli.since}` }
  return {}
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
