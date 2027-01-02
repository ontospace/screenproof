// Resolve imports using TypeScript's extension substitution, paths and JSONC parser.
// The same graph drives the checker and lowering, including synthetic file maps.
import { escapingModules, hasExportsObject, hasStableExports, requireSpecifiers } from "./commonjs-exports"
import { entryNeededImports, exportNeededImports } from "./demand-closure"
import { isJavaScript } from "./untyped-params"
import { workspaceResolver } from "./workspace-import"
import { readFileSync } from "node:fs"
import { dirname, relative, resolve } from "node:path"
import { createModuleHost, ModuleKind, ModuleResolutionKind, type CompilerOptions } from "../../lang/ts"
import { getCachedAst, type SharedAstCache, type TsModule, type TsSourceFile } from "../ast-utils"

export interface CrossModuleOptions {
  readonly entryPath: string
  readonly entryCode: string
  readonly ts: TsModule
  readonly files?: ReadonlyMap<string, string>
  readonly readFile?: (absPath: string) => string | undefined
  readonly astCache?: SharedAstCache
  readonly maxDepth?: number
  readonly demandDriven?: boolean
}

export type ImportBindings = ReadonlyMap<string, ReadonlyMap<string, string>>
export interface ResolvedUnit {
  readonly entry: TsSourceFile
  readonly dependencies: readonly TsSourceFile[]
  readonly unresolvedImports: readonly string[]
  readonly bindings: ImportBindings
}

const BUNDLER: CompilerOptions = { allowJs: true, module: ModuleKind.ESNext, moduleResolution: ModuleResolutionKind.Bundler }

const defaultReadFile = (path: string): string | undefined => {
  try {
    return readFileSync(path, "utf8")
  } catch {
    return undefined
  }
}

const moduleResolver = ({ entryPath, entryCode, files, readFile }: CrossModuleOptions) => {
  const texts = new Map<string, { path: string; code: string } | undefined>([[resolve(entryPath), { path: entryPath, code: entryCode }]])
  const reader = readFile ?? (files === undefined ? defaultReadFile : undefined)
  const read = (path: string) => {
    const abs = resolve(path)
    if (!texts.has(abs)) {
      // External packages can supply types without an implementation. Never
      // substitute an installed package for the project's source in a proof.
      if (abs.includes("/node_modules/")) return undefined
      const rel = relative(".", abs).replaceAll("\\", "/")
      const key = files?.has(abs) ? abs : files?.has(rel) ? rel : files?.has("./" + rel) ? "./" + rel : abs
      const code = files?.get(key) ?? reader?.(abs)
      texts.set(abs, code === undefined ? undefined : { path: key, code })
    }
    return texts.get(abs)
  }
  const host = createModuleHost((path) => read(path)?.code)
  const configs = new Map<string, Promise<CompilerOptions>>()
  const readOptions = async (dir: string): Promise<CompilerOptions> => {
    const path = resolve(dir, "tsconfig.json")
    if (read(path) === undefined) return dir === dirname(dir) ? BUNDLER : await optionsFor(dirname(dir))
    return { ...(await host.readConfig(path)), ...BUNDLER }
  }
  const optionsFor = (dir: string): Promise<CompilerOptions> => {
    const options = configs.get(dir) ?? readOptions(dir)
    configs.set(dir, options)
    return options
  }
  const workspace = workspaceResolver((path) => read(path)?.code, files, files === undefined && readFile === undefined)
  return {
    dispose: host.dispose,
    getModule: async (from: string, spec: string) => {
      const dir = dirname(resolve(from))
      const hit = await host.resolve(spec, dir, await optionsFor(dir))
      if (hit && !hit.isExternalLibraryImport && hit.extension !== ".json") return read(hit.resolvedFileName)
      const bare = !spec.startsWith(".") && !spec.startsWith("/")
      const local = bare ? await workspace(resolve(from), spec) : undefined
      return local ? read(local) : undefined
    },
  }
}

/** Walk local imports without assuming a bound on the length of a re-export chain. */
export const resolveCrossModuleUnit = async (opts: CrossModuleOptions): Promise<ResolvedUnit> => {
  const { ts, entryPath, entryCode, astCache } = opts
  const resolver = moduleResolver(opts)
  try {
    const entry = await getCachedAst(ts, astCache, entryPath, entryCode)
    const visited = new Set<string>([resolve(entryPath)])
    const dependencies: TsSourceFile[] = []
    const unresolvedSet = new Set<string>()
    const bindings = new Map<string, Map<string, string>>()
    const requested = new Map<string, Set<string>>()
    const processedExports = new Map<string, Set<string>>()
    const queue: { sf: TsSourceFile; depth: number; exports?: ReadonlySet<string> }[] = [{ sf: entry, depth: 0 }]
    // JavaScript files whose exports can have more than one value have no source to inline.
    const scripts = new Set<string>()
    const unstable = new Set<string>()
    let anyModule = false
    const recordRequest = (abs: string, exports: ReadonlySet<string> | undefined): boolean => {
      if (!opts.demandDriven || !exports) return false
      const prev = processedExports.get(abs) ?? new Set<string>()
      let added = false
      if (exports.has("*")) {
        if (!prev.has("*")) {
          prev.add("*")
          added = true
        }
      } else {
        for (const e of exports) {
          if (!prev.has("*") && !prev.has(e)) {
            prev.add(e)
            added = true
          }
        }
      }
      processedExports.set(abs, prev)
      return added
    }
    for (const { sf, depth, exports } of queue) {
      let edges = bindings.get(sf.fileName)
      if (!edges) {
        edges = new Map<string, string>()
        bindings.set(sf.fileName, edges)
      }
      if (opts.maxDepth !== undefined && depth >= opts.maxDepth) continue
      const required = requireSpecifiers(ts, sf)
      const escapes = escapingModules(ts, sf)
      const fallBackAll = isJavaScript(sf) && escapes.all
      anyModule ||= fallBackAll
      const demand = opts.demandDriven && !fallBackAll ? (sf === entry ? entryNeededImports(ts, sf) : exportNeededImports(ts, sf, exports ?? new Set(["*"]))) : undefined
      const imported = sf.statements.flatMap((stmt) => {
        if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) return []
        return stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier) ? [stmt.moduleSpecifier.text] : []
      })
      const specifiers = demand ? [...demand.keys()] : [...new Set([...imported, ...required])]
      for (const spec of specifiers) {
        const hit = await resolver.getModule(sf.fileName, spec)
        if (hit === undefined) {
          if (spec.startsWith(".") || spec.startsWith("@") || spec.startsWith("~/")) unresolvedSet.add(spec)
          continue
        }
        const child = await getCachedAst(ts, astCache, hit.path, hit.code)
        const script = hasExportsObject(ts, child)
        if (script) scripts.add(hit.path)
        if (script && (escapes.specifiers.has(spec) || !hasStableExports(ts, child))) unstable.add(hit.path)
        edges.set(spec, hit.path)
        const abs = resolve(hit.path)
        const needed = demand?.get(spec)
        if (visited.has(abs)) {
          if (recordRequest(abs, needed)) queue.push({ sf: child, depth: depth + 1, ...(needed ? { exports: needed } : {}) })
          continue
        }
        visited.add(abs)
        dependencies.push(child)
        if (needed) recordRequest(abs, needed)
        const reqSet = requested.get(abs) ?? new Set<string>()
        for (const e of needed ?? []) reqSet.add(e)
        requested.set(abs, reqSet)
        queue.push({ sf: child, depth: depth + 1, ...(needed ? { exports: needed } : {}) })
      }
    }
    for (const edges of bindings.values())
      for (const [spec, path] of edges) {
        if (!unstable.has(path) && !(anyModule && scripts.has(path))) continue
        edges.delete(spec)
        unresolvedSet.add(spec)
      }
    return { entry, dependencies, unresolvedImports: [...unresolvedSet], bindings }
  } finally {
    await resolver.dispose()
  }
}
