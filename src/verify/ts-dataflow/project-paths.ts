// Resolve the project's paths against the supplied source snapshot. Never
// load an installed declaration package in place of an executable body.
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

type Input = DataflowFile & { readonly sourceFile?: TsSourceFile }
export const projectPaths = <T extends Input>(ts: TsModule, files: readonly T[], read: (path: string) => string | undefined, cache?: SharedAstCache): readonly T[] => {
  const known = new Map(files.map((file) => [relative(file.path), file]))
  const names = new Set(known.keys())
  const configs = new Map<string, import("typescript").CompilerOptions | undefined>()
  const optionsFor = (path: string) => {
    for (const key of configCandidates(path)) {
      if (!configs.has(key)) {
        const text = read(key)
        if (text === undefined) configs.set(key, undefined)
        else {
          const dir = "/" + key.slice(0, -"tsconfig.json".length)
          // A local paths block replaces the inherited block as a whole.
          // Avoid guessing the base of an inherited alias.
          const { config, error } = ts.parseConfigFileTextToJson(key, text)
          const opts: unknown = error ? undefined : config?.compilerOptions
          const parsed = opts && typeof opts === "object" ? ts.convertCompilerOptionsFromJson(opts, dir) : undefined
          const settings = parsed?.options
          configs.set(key, settings?.paths ? { paths: settings.paths, baseUrl: settings.baseUrl ?? dir, moduleResolution: ts.ModuleResolutionKind.Bundler, allowJs: true } : {})
        }
      }
      const config = configs.get(key)
      if (config !== undefined) return config
    }
    return undefined
  }
  const host = {
    fileExists: (p: string) => known.has(relative(p)),
    readFile: (p: string) => known.get(relative(p))?.code,
    useCaseSensitiveFileNames: true,
  }
  return files.map((file) => {
    if (file.imports !== undefined) return file
    const options = optionsFor(file.path)
    if (!options?.paths) return file
    const from = relative(file.path)
    const sf = file.sourceFile?.text === file.code ? file.sourceFile : getCachedAst(ts, cache, file.path, file.code)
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
      const matches = Object.keys(options.paths).some((key) => {
        const star = key.indexOf("*")
        return star < 0 ? spec.text === key : spec.text.length >= key.length - 1 && spec.text.startsWith(key.slice(0, star)) && spec.text.endsWith(key.slice(star + 1))
      })
      if (!matches) continue
      const hit = ts.resolveModuleName(spec.text, "/" + from, options, host).resolvedModule
      if (hit && !hit.isExternalLibraryImport && known.has(relative(hit.resolvedFileName))) imports.set(spec.text, relative(hit.resolvedFileName))
    }
    return { ...file, imports }
  })
}
