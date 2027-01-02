// Resolve the project's paths against the supplied source snapshot. Never
// load an installed declaration package in place of an executable body.
import { dirname } from "node:path/posix"
import { createModuleHost, ModuleKind, ModuleResolutionKind, parseJsonc, type CompilerOptions } from "../../lang/ts"
import { mapAsync } from "../../lang/ts/async"
import { getCachedAst, resolveLocalTsImport, type SharedAstCache, type TsModule, type TsSourceFile } from "../ast-utils"
import type { DataflowFile } from "./program"

const relative = (path: string): string => path.replaceAll("\\", "/").replace(/^\.?\//, "")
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

type Input = DataflowFile & { readonly sourceFile?: TsSourceFile }
export const projectPaths = async <T extends Input>(
  ts: TsModule,
  files: readonly T[],
  read: (path: string) => string | undefined,
  cache?: SharedAstCache,
  workspace?: (from: string, spec: string) => Promise<string | undefined>,
  signal?: AbortSignal
): Promise<readonly T[]> => {
  const known = new Map(files.map((file) => [relative(file.path), file]))
  const names = new Set(known.keys())
  const configs = new Map<string, { readonly options?: CompilerOptions; readonly keys?: readonly string[] } | undefined>()
  const localConfigs = new Map<string, string>()
  const host = createModuleHost((path) => localConfigs.get(relative(path)) ?? known.get(relative(path))?.code)
  const optionsFor = async (path: string) => {
    for (const key of configCandidates(path)) {
      if (!configs.has(key)) {
        const text = read(key)
        if (text === undefined) configs.set(key, undefined)
        else {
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
            configs.set(key, {})
          else {
            localConfigs.set(key, JSON.stringify({ compilerOptions: { paths: settings.paths, baseUrl: settings.baseUrl ?? "." }, files: [] }))
            const options = { ...(await host.readConfig("/" + key)), module: ModuleKind.ESNext, moduleResolution: ModuleResolutionKind.Bundler, allowJs: true }
            configs.set(key, { options, keys: Object.keys(settings.paths) })
          }
        }
      }
      const config = configs.get(key)
      if (config !== undefined) return config
    }
    return undefined
  }
  try {
    // Reuse the compiler's parse batch. A fresh server snapshot per file
    // costs more than the lowering for large monorepos.
    const ready = new Map<string, TsSourceFile>()
    const pending: T[] = []
    for (const file of files) {
      if (signal?.aborted) return files
      if (file.imports !== undefined) continue
      if (!workspace && !(await optionsFor(file.path))?.options) continue
      const tree = file.sourceFile ?? (cache instanceof Map ? cache.get(file.path) : undefined)
      if (tree?.text === file.code) ready.set(file.path, tree)
      else pending.push(file)
    }
    if (!cache || cache instanceof Map) for (const [name, tree] of await ts.parseSources(pending)) ready.set(name, tree)
    // Explicit tsconfig aliases are absolute after readConfig. The module
    // host only sees local sources and metadata. There is no node_modules
    // fallback, so importers with one config share an alias lookup.
    const hits = new Map<CompilerOptions, Map<string, string | undefined>>()
    const alias = async (from: string, spec: string, options: CompilerOptions) => {
      const prior = hits.get(options) ?? new Map<string, string | undefined>()
      if (!prior.has(spec)) {
        const hit = await host.resolve(spec, dirname("/" + from), options)
        prior.set(spec, hit && !hit.isExternalLibraryImport && known.has(relative(hit.resolvedFileName)) ? relative(hit.resolvedFileName) : undefined)
        hits.set(options, prior)
      }
      return prior.get(spec)
    }
    const resolved = await mapAsync(files, async (file) => {
      if (signal?.aborted || file.imports !== undefined) return file
      const { options, keys } = (await optionsFor(file.path)) ?? {}
      if ((!options || !keys) && !workspace) return file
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
        // Only use explicit path mappings. A base directory synthesized for
        // a relative paths entry must not capture unrelated bare packages.
        const matches = keys?.some((key) => {
          const star = key.indexOf("*")
          return star < 0 ? spec.text === key : spec.text.length >= key.length - 1 && spec.text.startsWith(key.slice(0, star)) && spec.text.endsWith(key.slice(star + 1))
        })
        const hit = matches && options ? await alias(from, spec.text, options) : undefined
        if (hit) imports.set(spec.text, hit)
        else if (workspace && (ts.isImportDeclaration(spec.parent) || ts.isExportDeclaration(spec.parent))) {
          const target = await workspace(from, spec.text)
          if (target) imports.set(spec.text, target)
        }
      }
      return { ...file, imports }
    })
    return resolved
  } finally {
    await host.dispose()
  }
}
