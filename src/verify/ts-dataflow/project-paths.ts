// Resolve the project's paths against the supplied source snapshot. Never
// load an installed declaration package in place of an executable body.
import { dirname, join, normalize } from "node:path/posix"
import { parseJsonc } from "../../lang/ts"
import { mapAsync } from "../../lang/ts/async"
import { getCachedAst, resolveLocalTsImport, type SharedAstCache, type TsModule, type TsSourceFile } from "../ast-utils"
import type { DataflowFile } from "./program"
import { packageAt, runtimeImport, type Manifest } from "./workspace-config"

const relative = (path: string): string => path.replaceAll("\\", "/").replace(/^\.?\//, "")
const DECLARATION_RE = /\.d\.[cm]?ts$/i
const isSafeRepoTarget = (p: string): boolean =>
  p.length > 0 && !p.startsWith("/") && !p.includes(":") && p.split("/").every((seg) => seg.length > 0 && seg !== ".." && seg !== "." && seg.toLowerCase() !== "node_modules")

export const configCandidates = function* (path: string): Generator<string> {
  const parts = relative(path).split("/")
  if (parts.includes("..")) return
  parts.pop()
  for (;;) {
    yield [...parts, "tsconfig.json"].join("/")
    if (!parts.length) break
    parts.pop()
  }
}

interface LocalConfig {
  readonly compilerOptions?: { readonly baseUrl?: string; readonly paths?: Readonly<Record<string, readonly string[]>> }
}

interface ParsedPathsConfig {
  readonly baseDir: string
  readonly exact: ReadonlyMap<string, readonly string[]>
  readonly wildcards: readonly { readonly prefix: string; readonly suffix: string; readonly targets: readonly string[] }[]
}

const compilePathsConfig = (configPath: string, paths: Readonly<Record<string, readonly string[]>>, baseUrl: string | undefined): ParsedPathsConfig => {
  const baseDir = normalize(join(dirname(configPath), baseUrl ?? "."))
  const exact = new Map<string, readonly string[]>()
  const wildcards: { readonly prefix: string; readonly suffix: string; readonly targets: readonly string[] }[] = []
  for (const [key, targets] of Object.entries(paths)) {
    const star = key.indexOf("*")
    if (star < 0) {
      exact.set(key, targets)
      continue
    }
    // Follow TypeScript semantics: ignore patterns containing more than one wildcard.
    if (key.lastIndexOf("*") !== star) continue
    wildcards.push({ prefix: key.slice(0, star), suffix: key.slice(star + 1), targets })
  }
  return { baseDir, exact, wildcards }
}

const resolveFromPaths = (cfg: ParsedPathsConfig, spec: string, names: ReadonlySet<string>): string | undefined => {
  let targets = cfg.exact.get(spec)
  let matched = ""
  if (targets === undefined) {
    let bestPrefixLen = -1
    for (const pat of cfg.wildcards) {
      if (spec.length < pat.prefix.length + pat.suffix.length) continue
      if (!spec.startsWith(pat.prefix) || !spec.endsWith(pat.suffix)) continue
      // Longest wildcard prefix wins; preserve declaration order on ties.
      if (pat.prefix.length > bestPrefixLen) {
        bestPrefixLen = pat.prefix.length
        targets = pat.targets
        matched = spec.slice(pat.prefix.length, pat.suffix.length > 0 ? spec.length - pat.suffix.length : spec.length)
      }
    }
  }
  if (targets === undefined) return undefined
  for (const rawTarget of targets) {
    const substituted = rawTarget.includes("*") ? rawTarget.replace("*", matched) : rawTarget
    if (substituted.startsWith("/") || substituted.includes(":")) continue
    const joined = normalize(cfg.baseDir === "." ? substituted : `${cfg.baseDir}/${substituted}`)
    if (!isSafeRepoTarget(joined) || DECLARATION_RE.test(joined)) continue
    const hit = resolveLocalTsImport("__root__", `./${joined}`, names)
    if (hit !== undefined && !DECLARATION_RE.test(hit)) return hit
  }
  return undefined
}

type Input = DataflowFile & { readonly sourceFile?: TsSourceFile }
export const projectPaths = async <T extends Input>(
  ts: TsModule,
  files: readonly T[],
  read: (path: string) => string | undefined,
  cache?: SharedAstCache,
  workspace?: (from: string, spec: string) => Promise<string | undefined>,
  signal?: AbortSignal,
  subpath?: (from: string, spec: string) => Promise<string | undefined> | string | undefined
): Promise<readonly (T & Pick<DataflowFile, "imports">)[]> => {
  const known = new Map(files.map((file) => [relative(file.path), file]))
  const names = new Set(known.keys())
  const configs = new Map<string, Promise<ParsedPathsConfig | null | undefined>>()
  const manifests = new Map<string, Manifest | null | undefined>()
  const loadConfig = (key: string): Promise<ParsedPathsConfig | null | undefined> => {
    const prior = configs.get(key)
    if (prior !== undefined) return prior
    const promise = (async (): Promise<ParsedPathsConfig | null | undefined> => {
      const text = read(key)
      if (text === undefined) return undefined
      // A local paths block replaces the inherited block as a whole.
      // Avoid guessing the base of an inherited alias.
      const { config, error } = await parseJsonc(key, text)
      const settings = error === undefined ? (config as LocalConfig | undefined)?.compilerOptions : undefined
      if (
        !settings?.paths ||
        typeof settings.paths !== "object" ||
        Array.isArray(settings.paths) ||
        (settings.baseUrl !== undefined && typeof settings.baseUrl !== "string") ||
        Object.values(settings.paths).some((v) => !Array.isArray(v) || v.some((target) => typeof target !== "string"))
      )
        return null
      return compilePathsConfig(key, settings.paths, settings.baseUrl)
    })()
    configs.set(key, promise)
    return promise
  }
  const optionsFor = async (path: string): Promise<ParsedPathsConfig | undefined> => {
    for (const key of configCandidates(path)) {
      const config = await loadConfig(key)
      if (config !== undefined) return config ?? undefined
    }
    return undefined
  }
  const packageScopeFor = (path: string): { readonly dir: string; readonly manifest: Manifest } | undefined => {
    for (const key of configCandidates(path)) {
      const dir = dirname(key)
      if (!manifests.has(dir)) {
        const text = read(join(dir, "package.json"))
        manifests.set(dir, text === undefined ? undefined : (packageAt(text) ?? null))
      }
      const manifest = manifests.get(dir)
      if (manifest !== undefined) return manifest === null ? undefined : { dir, manifest }
    }
    return undefined
  }
  const defaultSubpath = (from: string, spec: string): string | undefined => {
    const scope = packageScopeFor(from)
    if (!scope) return undefined
    const entry = runtimeImport(scope.manifest, spec)
    if (typeof entry !== "string") return undefined
    const target = scope.dir === "." ? entry : join(scope.dir, entry)
    return known.has(target) ? target : undefined
  }
  const hasSubpathImports = (path: string): boolean => {
    if (subpath) return true
    const scope = packageScopeFor(path)
    return scope !== undefined && "imports" in scope.manifest
  }
  // Reuse the compiler's parse batch. A fresh server snapshot per file
  // costs more than the lowering for large monorepos.
  const ready = new Map<string, TsSourceFile>()
  const pending: T[] = []
  const cachedGets: Promise<void>[] = []
  for (const file of files) {
    if (signal?.aborted) return files
    if (file.imports !== undefined) continue
    if (!workspace && !(await optionsFor(file.path)) && !hasSubpathImports(file.path)) continue
    const tree = file.sourceFile ?? (cache instanceof Map ? cache.get(file.path) : undefined)
    if (tree?.text === file.code) {
      ready.set(file.path, tree)
    } else if (cache !== undefined && !(cache instanceof Map) && cache.has(file.path, file.code)) {
      cachedGets.push(cache.get(file.path, file.code).then((sf) => void ready.set(file.path, sf)))
    } else {
      pending.push(file)
    }
  }
  if (cachedGets.length > 0) await Promise.all(cachedGets)
  if (pending.length > 0) for (const [name, tree] of await ts.parseSources(pending)) ready.set(name, tree)
  const resolved = await mapAsync(files, async (file) => {
    if (signal?.aborted || file.imports !== undefined) return file
    const cfg = await optionsFor(file.path)
    const wantsSubpath = hasSubpathImports(file.path)
    if (!cfg && !workspace && !wantsSubpath) return file
    const from = relative(file.path)
    const sf = ready.get(file.path) ?? (await getCachedAst(ts, cache, file.path, file.code))
    const imports = new Map<string, string>()
    for (const spec of sf.imports) {
      if (signal?.aborted) return file
      if (!ts.isStringLiteralLike(spec)) continue
      if (spec.text.startsWith(".")) {
        const hit = resolveLocalTsImport(from, spec.text, names)
        if (hit) imports.set(spec.text, hit)
        continue
      }
      if (spec.text.startsWith("#")) {
        const hit = subpath ? await subpath(from, spec.text) : defaultSubpath(from, spec.text)
        if (hit) imports.set(spec.text, hit)
        continue
      }
      // Only use explicit path mappings. A base directory synthesized for
      // a relative paths entry must not capture unrelated bare packages.
      const hit = cfg !== undefined ? resolveFromPaths(cfg, spec.text, names) : undefined
      if (hit) imports.set(spec.text, hit)
      else if (workspace && (ts.isImportDeclaration(spec.parent) || ts.isExportDeclaration(spec.parent))) {
        const target = await workspace(from, spec.text)
        if (target) imports.set(spec.text, target)
      }
    }
    return { ...file, imports }
  })
  return resolved
}
