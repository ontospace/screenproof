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
  cache?: SharedAstCache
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
          if (!settings?.paths) configs.set(key, {})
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
  const resolved = await mapAsync(files, async (file) => {
    if (file.imports !== undefined) return file
    const { options, keys } = (await optionsFor(file.path)) ?? {}
    if (!options || !keys) return file
    const from = relative(file.path)
    const sf = file.sourceFile?.text === file.code ? file.sourceFile : await getCachedAst(ts, cache, file.path, file.code)
    const imports = new Map<string, string>()
    for (const stmt of sf.statements) {
      if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) continue
      const spec = stmt.moduleSpecifier
      if (!spec || !ts.isStringLiteralLike(spec)) continue
      if (spec.text.startsWith(".")) {
        const hit = resolveLocalTsImport(from, spec.text, names)
        if (hit) imports.set(spec.text, hit)
        continue
      }
      // Only use explicit path mappings. A base directory synthesized for
      // a relative paths entry must not capture unrelated bare packages.
      const matches = keys.some((key) => {
        const star = key.indexOf("*")
        return star < 0 ? spec.text === key : spec.text.length >= key.length - 1 && spec.text.startsWith(key.slice(0, star)) && spec.text.endsWith(key.slice(star + 1))
      })
      if (!matches) continue
      const hit = await host.resolve(spec.text, dirname("/" + from), options)
      if (hit && !hit.isExternalLibraryImport && known.has(relative(hit.resolvedFileName))) imports.set(spec.text, relative(hit.resolvedFileName))
    }
    return { ...file, imports }
  })
  await host.dispose()
  return resolved
}
