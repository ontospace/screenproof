import { resolveLocalTsImport, type TsModule, type TsSourceFile } from "../../verify/ast-utils"
import { createDataflowProgram, type DataflowFile, type DataflowProgram } from "../../verify/ts-dataflow"
import type { FrameworkVerifyContext } from "../types"

export type SvelteTypeContext = (source: TsSourceFile) => DataflowProgram | undefined

interface Manifest {
  name?: string
  types?: string
  exports?: Record<string, { types?: string }>
  dependencies?: Record<string, string>
  devDependencies?: Record<string, string>
  compilerOptions?: { rootDir?: string; outDir?: string; declaration?: boolean }
}

// Build a type graph from the supplied project snapshot only. A workspace
// package may declare its emitted .d.ts entry before the build exists. In
// that case invert its explicit TypeScript rootDir/outDir mapping.
export const svelteTypeContext = (ts: TsModule, ctx: FrameworkVerifyContext): SvelteTypeContext => {
  const project = ctx.project
  if (!project) return () => undefined
  const files = new Set(project.files)
  const metadata = new Map<string, Manifest>()
  for (const file of files) {
    if (file !== "package.json" && !file.endsWith("/package.json")) continue
    const content = project.readFile(file)
    if (content === undefined) continue
    const parsed = ts.parseConfigFileTextToJson(file, content)
    if (!parsed.error && parsed.config && typeof parsed.config === "object") metadata.set(file.slice(0, -"package.json".length), parsed.config)
  }
  const packages = new Map<string, string | undefined>()
  for (const [dir, entry] of metadata) {
    if (typeof entry.name !== "string") continue
    const name = entry.name
    if (packages.has(name)) {
      packages.set(name, undefined)
      continue
    }
    const types = entry.exports?.["."]?.types ?? entry.types
    if (typeof types !== "string") continue
    const declaration = types.replace(/^\.\//, "")
    if (files.has(dir + declaration)) {
      packages.set(name, dir + declaration)
      continue
    }
    const config = dir + "tsconfig.json"
    if (!files.has(config) || !declaration.endsWith(".d.ts")) continue
    const options = ts.parseConfigFileTextToJson(config, project.readFile(config) ?? "").config as Manifest | undefined
    const o = options?.compilerOptions
    if (!o?.declaration || typeof o.rootDir !== "string" || typeof o.outDir !== "string") continue
    const out = o.outDir.replace(/^\.\//, "").replace(/\/$/, "") + "/"
    if (!declaration.startsWith(out)) continue
    const input = dir + o.rootDir.replace(/^\.\//, "").replace(/\/$/, "") + "/" + declaration.slice(out.length, -5) + ".ts"
    if (files.has(input)) packages.set(name, input)
  }
  const dependency = (path: string, name: string) => {
    if (name.startsWith(".")) return resolveLocalTsImport(path, name, files)
    const owner = [...metadata.keys()].filter((dir) => path.startsWith(dir)).sort((a, b) => b.length - a.length)[0]
    if (owner === undefined) return
    const entry = metadata.get(owner)!
    const version = entry.dependencies?.[name] ?? entry.devDependencies?.[name]
    if (typeof version === "string" && version.startsWith("workspace:")) return packages.get(name)
    return
  }
  return (source) => {
    const inputs = new Map<string, DataflowFile>()
    const include = (path: string, code: string, modules: readonly string[]) => {
      const imports = new Map<string, string>()
      inputs.set(path, { path, code, imports })
      for (const name of modules) {
        const target = dependency(path, name)
        if (!target || !/\.[mc]?tsx?$/.test(target)) continue
        if (!inputs.has(target)) {
          const text = project.readFile(target)
          if (text === undefined) continue
          include(
            target,
            text,
            ts.preProcessFile(text, true, true).importedFiles.map((f) => f.fileName)
          )
        }
        imports.set(name, target)
      }
    }
    const modules = source.statements.flatMap((s) => {
      if (!ts.isImportDeclaration(s) || !ts.isStringLiteral(s.moduleSpecifier)) return []
      const clause = s.importClause
      const names = clause?.namedBindings
      return clause?.isTypeOnly || (names && ts.isNamedImports(names) && names.elements.some((e) => e.isTypeOnly)) ? [s.moduleSpecifier.text] : []
    })
    include(source.fileName, source.text, modules)
    return inputs.size > 1 ? createDataflowProgram(ts, [...inputs.values()]) : undefined
  }
}
