// Resolve imports using TypeScript's extension substitution, paths and JSONC parser.
// The same graph drives the checker and lowering, including synthetic file maps.
import { workspaceResolver } from "./workspace-import"
import { readFileSync } from "node:fs"
import { dirname, relative, resolve } from "node:path"
import { getCachedAst, type SharedAstCache, type TsModule, type TsSourceFile } from "../ast-utils"

export interface CrossModuleOptions {
  readonly entryPath: string
  readonly entryCode: string
  readonly ts: TsModule
  readonly files?: ReadonlyMap<string, string>
  readonly readFile?: (absPath: string) => string | undefined
  readonly astCache?: SharedAstCache
  readonly maxDepth?: number
}

export type ImportBindings = ReadonlyMap<string, ReadonlyMap<string, string>>
export interface ResolvedUnit {
  readonly entry: TsSourceFile
  readonly dependencies: readonly TsSourceFile[]
  readonly unresolvedImports: readonly string[]
  readonly bindings: ImportBindings
}

const defaultReadFile = (path: string): string | undefined => {
  try {
    return readFileSync(path, "utf8")
  } catch {
    return undefined
  }
}

const moduleResolver = ({ ts, entryPath, entryCode, files, readFile }: CrossModuleOptions) => {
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
  const host = {
    readFile: (p: string) => read(p)?.code,
    fileExists: (p: string) => read(p) !== undefined,
    readDirectory: (): string[] => [],
    useCaseSensitiveFileNames: true,
  }
  const configs = new Map<string, import("typescript").CompilerOptions>()
  const optionsFor = (dir: string): import("typescript").CompilerOptions => {
    const cached = configs.get(dir)
    if (cached !== undefined) return cached
    const path = resolve(dir, "tsconfig.json")
    const raw = host.readFile(path)
    const parent = dirname(dir)
    const options =
      raw !== undefined ? ts.parseJsonSourceFileConfigFileContent(ts.parseJsonText(path, raw), host, dir, undefined, path).options : dir === parent ? {} : optionsFor(parent)
    configs.set(dir, options)
    return options
  }
  const workspace = workspaceResolver(ts, host.readFile, files, files === undefined && readFile === undefined)
  return (from: string, spec: string) => {
    const abs = resolve(from)
    const options = optionsFor(dirname(abs))
    const bare = !spec.startsWith(".") && !spec.startsWith("/")
    const hit = ts.resolveModuleName(
      spec,
      abs,
      {
        ...options,
        allowJs: true,
        moduleResolution: ts.ModuleResolutionKind.Bundler,
      },
      host
    ).resolvedModule
    if (hit && !hit.isExternalLibraryImport && hit.extension !== ts.Extension.Json) return read(hit.resolvedFileName)
    const local = bare ? workspace(abs, spec) : undefined
    return local ? read(local) : undefined
  }
}

/** Walk local imports without assuming a bound on the length of a re-export chain. */
export const resolveCrossModuleUnit = (opts: CrossModuleOptions): ResolvedUnit => {
  const { ts, entryPath, entryCode, astCache } = opts
  const getModule = moduleResolver(opts)
  const entry = getCachedAst(ts, astCache, entryPath, entryCode)
  const visited = new Set<string>([resolve(entryPath)])
  const dependencies: TsSourceFile[] = []
  const unresolvedImports: string[] = []
  const bindings = new Map<string, Map<string, string>>()
  const queue = [{ sf: entry, depth: 0 }]
  for (const { sf, depth } of queue) {
    const edges = new Map<string, string>()
    bindings.set(sf.fileName, edges)
    if (opts.maxDepth !== undefined && depth >= opts.maxDepth) continue
    for (const stmt of sf.statements) {
      if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) continue
      if (!stmt.moduleSpecifier || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
      const spec = stmt.moduleSpecifier.text
      const hit = getModule(sf.fileName, spec)
      if (hit === undefined) {
        if (spec.startsWith(".") || spec.startsWith("@") || spec.startsWith("~/")) unresolvedImports.push(spec)
        continue
      }
      edges.set(spec, hit.path)
      if (visited.has(resolve(hit.path))) continue
      visited.add(resolve(hit.path))
      const child = getCachedAst(ts, astCache, hit.path, hit.code)
      dependencies.push(child)
      queue.push({ sf: child, depth: depth + 1 })
    }
  }
  return { entry, dependencies, unresolvedImports, bindings }
}
