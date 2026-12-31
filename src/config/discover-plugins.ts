// lemmascript-exempt(io-adapter): Discovers and validates Screenproof plugins declared via package.json "screenproof" or exports["./screenproof"].
import { existsSync, readFileSync, realpathSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import type { FrameworkPlugin } from "../frameworks/types"
import type { ScreenproofPlugin } from "../kernel/types"

export interface DiscoveredPluginEntry {
  readonly packageName: string
  readonly entryPath: string
  readonly kind: "plugin" | "framework-plugin" | "both"
  readonly pluginName?: string
  readonly frameworkPluginId?: string
}

export interface DiscoveredPluginsResult {
  readonly plugins: readonly ScreenproofPlugin[]
  readonly frameworkPlugins: readonly FrameworkPlugin[]
  readonly discovered: readonly DiscoveredPluginEntry[]
  readonly warnings: readonly string[]
}

const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)

const isScreenproofPlugin = (v: unknown): v is ScreenproofPlugin => isRecord(v) && typeof v.name === "string" && typeof v.version === "string" && Array.isArray(v.rules)

const isValidPhase = (phase: unknown): boolean => phase === "deep" || phase === "extract"

const hasFrameworkMeta = (v: Record<string, unknown>): boolean => typeof v.id === "string" && typeof v.displayName === "string" && isValidPhase(v.phase)

const hasFrameworkCollections = (v: Record<string, unknown>): boolean => Array.isArray(v.packages) && Array.isArray(v.kernels) && Array.isArray(v.rules)

const hasFrameworkFns = (v: Record<string, unknown>): boolean => typeof v.cue === "function" && typeof v.verify === "function"

const isFrameworkPlugin = (v: unknown): v is FrameworkPlugin => isRecord(v) && hasFrameworkMeta(v) && hasFrameworkCollections(v) && hasFrameworkFns(v)

const readJsonObject = (filePath: string): Record<string, unknown> | undefined => {
  try {
    const parsed: unknown = JSON.parse(readFileSync(filePath, "utf8"))
    return isRecord(parsed) ? parsed : undefined
  } catch {
    return undefined
  }
}

const addKeys = (names: Set<string>, field: unknown): void => {
  if (!isRecord(field)) return
  for (const k of Object.keys(field)) names.add(k)
}

const collectDepNames = (pkg: Record<string, unknown>): readonly string[] => {
  const names = new Set<string>()
  addKeys(names, pkg.dependencies)
  addKeys(names, pkg.devDependencies)
  return [...names]
}

const readDepPkgAt = (dir: string, depName: string): { readonly pkgDir: string; readonly pkg: Record<string, unknown> } | undefined => {
  const pkgDir = join(dir, "node_modules", depName)
  const pkgPath = join(pkgDir, "package.json")
  const pkg = existsSync(pkgPath) ? readJsonObject(pkgPath) : undefined
  return pkg !== undefined ? { pkgDir, pkg } : undefined
}

const findDependencyPackageJson = (startDir: string, depName: string): { readonly pkgDir: string; readonly pkg: Record<string, unknown> } | undefined => {
  let dir = resolve(startDir)
  for (let depth = 0; depth < 32; depth += 1) {
    const hit = readDepPkgAt(dir, depName)
    if (hit !== undefined) return hit
    const parent = dirname(dir)
    if (parent === dir) break
    dir = parent
  }
  return undefined
}

const EXPORT_KEYS = ["import", "default", "module"] as const

const pickExportTarget = (entry: unknown): string | undefined => {
  if (typeof entry === "string") return entry
  if (!isRecord(entry)) return undefined
  const key = EXPORT_KEYS.find((k) => typeof entry[k] === "string")
  return key !== undefined ? (entry[key] as string) : undefined
}

const extractScreenproofEntry = (pkg: Record<string, unknown>): string | undefined => {
  if (typeof pkg.screenproof === "string") return pkg.screenproof
  return isRecord(pkg.exports) ? pickExportTarget(pkg.exports["./screenproof"]) : undefined
}

const isInsideRoot = (rootDir: string, targetPath: string): boolean => {
  const rel = relative(rootDir, targetPath)
  return rel.length > 0 && !rel.startsWith("..") && !isAbsolute(rel)
}

const checkRealInsideRoot = (pkgDir: string, candidate: string, depName: string, rawEntry: string, warnings: string[]): string | undefined => {
  if (!existsSync(candidate)) {
    warnings.push(`Plugin "${depName}" entry not found: "${rawEntry}".`)
    return undefined
  }
  const realTarget = realpathSync(candidate)
  if (!isInsideRoot(realpathSync(pkgDir), realTarget)) {
    warnings.push(`Plugin "${depName}" rejected: symlink "${rawEntry}" escapes dependency root.`)
    return undefined
  }
  return realTarget
}

const resolveSafeEntry = (pkgDir: string, depName: string, rawEntry: string, warnings: string[]): string | undefined => {
  if (isAbsolute(rawEntry)) {
    warnings.push(`Plugin "${depName}" rejected: entry "${rawEntry}" escapes dependency root.`)
    return undefined
  }
  const candidate = resolve(pkgDir, rawEntry)
  if (!isInsideRoot(pkgDir, candidate)) {
    warnings.push(`Plugin "${depName}" rejected: path traversal "${rawEntry}" escapes dependency root.`)
    return undefined
  }
  return checkRealInsideRoot(pkgDir, candidate, depName, rawEntry, warnings)
}

const isNonNullish = (v: unknown): boolean => v !== undefined && v !== null

const collectExportsFromModule = (mod: Record<string, unknown>): readonly unknown[] => {
  const seen = new Set<unknown>()
  const out: unknown[] = []
  const push = (val: unknown): void => {
    if (!isNonNullish(val) || seen.has(val)) return
    seen.add(val)
    out.push(val)
  }
  push(mod.default)
  for (const val of Object.values(mod)) push(val)
  return out
}

const classifyKind = (isPlugin: boolean, isFramework: boolean): DiscoveredPluginEntry["kind"] => {
  if (isPlugin && isFramework) return "both"
  return isPlugin ? "plugin" : "framework-plugin"
}

const entryExtras = (val: unknown, isPlugin: boolean, isFramework: boolean): { readonly pluginName?: string; readonly frameworkPluginId?: string } => ({
  ...(isPlugin ? { pluginName: (val as ScreenproofPlugin).name } : {}),
  ...(isFramework ? { frameworkPluginId: (val as FrameworkPlugin).id } : {}),
})

const pushPluginEntry = (val: unknown, depName: string, entryPath: string, isPlugin: boolean, isFramework: boolean, discovered: DiscoveredPluginEntry[]): void => {
  if (isPlugin || isFramework) {
    discovered.push({ packageName: depName, entryPath, kind: classifyKind(isPlugin, isFramework), ...entryExtras(val, isPlugin, isFramework) })
  }
}

const recordCandidateExport = (
  val: unknown,
  depName: string,
  entryPath: string,
  plugins: ScreenproofPlugin[],
  frameworkPlugins: FrameworkPlugin[],
  discovered: DiscoveredPluginEntry[]
): void => {
  const isPlugin = isScreenproofPlugin(val)
  const isFramework = isFrameworkPlugin(val)
  if (isPlugin) plugins.push(val)
  if (isFramework) frameworkPlugins.push(val)
  pushPluginEntry(val, depName, entryPath, isPlugin, isFramework, discovered)
}

const warnIfEmptyExports = (depName: string, rawEntry: string, before: number, after: number, warnings: string[]): void => {
  if (after === before) warnings.push(`Plugin "${depName}" (${rawEntry}) exported no valid ScreenproofPlugin or FrameworkPlugin.`)
}

const importPluginExports = async (
  depName: string,
  rawEntry: string,
  entryPath: string,
  plugins: ScreenproofPlugin[],
  frameworkPlugins: FrameworkPlugin[],
  discovered: DiscoveredPluginEntry[],
  warnings: string[]
): Promise<void> => {
  try {
    const mod = (await import(pathToFileURL(entryPath).href)) as Record<string, unknown>
    const before = discovered.length
    for (const val of collectExportsFromModule(mod)) recordCandidateExport(val, depName, entryPath, plugins, frameworkPlugins, discovered)
    warnIfEmptyExports(depName, rawEntry, before, discovered.length, warnings)
  } catch (err) {
    warnings.push(`Plugin "${depName}" failed to load: ${err instanceof Error ? err.message : String(err)}`)
  }
}

const tryLoadEntry = async (
  found: { readonly pkgDir: string; readonly pkg: Record<string, unknown> },
  depName: string,
  plugins: ScreenproofPlugin[],
  frameworkPlugins: FrameworkPlugin[],
  discovered: DiscoveredPluginEntry[],
  warnings: string[]
): Promise<void> => {
  const rawEntry = extractScreenproofEntry(found.pkg)
  if (rawEntry === undefined) return
  const entryPath = resolveSafeEntry(found.pkgDir, depName, rawEntry, warnings)
  if (entryPath !== undefined) await importPluginExports(depName, rawEntry, entryPath, plugins, frameworkPlugins, discovered, warnings)
}

const loadDependencyPlugin = async (
  rootDir: string,
  depName: string,
  plugins: ScreenproofPlugin[],
  frameworkPlugins: FrameworkPlugin[],
  discovered: DiscoveredPluginEntry[],
  warnings: string[]
): Promise<void> => {
  const found = findDependencyPackageJson(rootDir, depName)
  if (found !== undefined) await tryLoadEntry(found, depName, plugins, frameworkPlugins, discovered, warnings)
}

const emptyResult = (warnings: readonly string[] = []): DiscoveredPluginsResult => ({
  plugins: [],
  frameworkPlugins: [],
  discovered: [],
  warnings,
})

const discoverFromPkg = async (rootDir: string, pkg: Record<string, unknown>): Promise<DiscoveredPluginsResult> => {
  const plugins: ScreenproofPlugin[] = []
  const frameworkPlugins: FrameworkPlugin[] = []
  const discovered: DiscoveredPluginEntry[] = []
  const warnings: string[] = []
  for (const depName of collectDepNames(pkg)) await loadDependencyPlugin(rootDir, depName, plugins, frameworkPlugins, discovered, warnings)
  return { plugins, frameworkPlugins, discovered, warnings }
}

/**
 * Discover and dynamically load Screenproof plugins declared by dependencies in `<rootDir>/package.json`
 * via `"screenproof": "<entry>"` or `"exports": { "./screenproof": "<entry>" }`.
 * Never throws on load or traversal errors; records issues in `warnings`.
 */
export const discoverPackagePlugins = async (rootDir: string, opts: { readonly enabled?: boolean } = {}): Promise<DiscoveredPluginsResult> => {
  const pkgPath = join(rootDir, "package.json")
  if (opts.enabled === false || !existsSync(pkgPath)) return emptyResult()
  const pkg = readJsonObject(pkgPath)
  return pkg === undefined ? emptyResult([`Invalid package.json at ${pkgPath}.`]) : discoverFromPkg(rootDir, pkg)
}
