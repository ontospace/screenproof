// Resolves local relative TypeScript imports into a self-contained compilation unit.
import { existsSync, readFileSync } from "node:fs"
import { dirname, resolve } from "node:path"
import { getCachedAst, resolveLocalTsImport, type SharedAstCache, type TsModule, type TsSourceFile } from "./../ast-utils"

export interface CrossModuleOptions {
  readonly entryPath: string
  readonly entryCode: string
  readonly ts: TsModule
  readonly files?: ReadonlyMap<string, string>
  readonly readFile?: (absPath: string) => string | undefined
  readonly astCache?: SharedAstCache
  readonly maxDepth?: number
}

export interface ResolvedUnit {
  readonly entry: TsSourceFile
  readonly dependencies: readonly TsSourceFile[]
  readonly unresolvedImports: readonly string[]
}

const collectSpecifiers = (ts: TsModule, sf: TsSourceFile): readonly string[] => {
  const out: string[] = []
  for (const stmt of sf.statements) {
    if ((ts.isImportDeclaration(stmt) || ts.isExportDeclaration(stmt)) && stmt.moduleSpecifier !== undefined && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const spec = stmt.moduleSpecifier.text
      if (spec.startsWith(".") || spec.startsWith("@/") || spec.startsWith("~/") || spec.startsWith("@")) out.push(spec)
    }
  }
  return out
}

interface TsPathsConfig {
  readonly baseDir: string
  readonly paths: readonly { readonly prefix: string; readonly suffix: string; readonly targets: readonly string[] }[]
}

const loadTsPaths = (startFile: string, readFile: (p: string) => string | undefined): TsPathsConfig | undefined => {
  let dir = dirname(resolve(startFile))
  for (let i = 0; i < 6; i += 1) {
    const raw = readFile(resolve(dir, "tsconfig.json"))
    if (raw !== undefined) {
      try {
        const cleaned = raw
          .replace(/\/\*[\s\S]*?\*\//g, "")
          .replace(/^\s*\/\/.*$/gm, "")
          .replace(/,(\s*[}\]])/g, "$1")
        const parsed = JSON.parse(cleaned) as { compilerOptions?: { baseUrl?: string; paths?: Record<string, string[]> } }
        const co = parsed.compilerOptions
        if (co?.paths && typeof co.paths === "object") {
          const baseDir = co.baseUrl ? resolve(dir, co.baseUrl) : dir
          const paths = Object.entries(co.paths).map(([pat, targets]) => {
            const star = pat.indexOf("*")
            return star >= 0 ? { prefix: pat.slice(0, star), suffix: pat.slice(star + 1), targets } : { prefix: pat, suffix: "", targets }
          })
          return { baseDir, paths }
        }
      } catch {
        // Ignore unparseable tsconfig.json and continue upward.
      }
    }
    const parent = dirname(dir)
    if (parent === dir) break
    dir = parent
  }
  return undefined
}

const tryResolveAlias = (
  specifier: string,
  tsPaths: TsPathsConfig | undefined,
  readFile: (p: string) => string | undefined
): { readonly path: string; readonly code: string } | undefined => {
  if (tsPaths === undefined) return undefined
  for (const rule of tsPaths.paths) {
    if (!specifier.startsWith(rule.prefix) || !specifier.endsWith(rule.suffix)) continue
    const mid = specifier.slice(rule.prefix.length, specifier.length - rule.suffix.length)
    for (const target of rule.targets) {
      const mapped = target.includes("*") ? target.replace("*", mid) : target
      const hit = tryResolveOnDisk(resolve(tsPaths.baseDir, "entry.ts"), `./${mapped.replace(/^\.\//, "")}`, readFile)
      if (hit !== undefined) return hit
    }
  }
  return undefined
}

const tryResolveOnDisk = (fromAbs: string, specifier: string, readFile: (p: string) => string | undefined): { readonly path: string; readonly code: string } | undefined => {
  const base = resolve(dirname(fromAbs), specifier)
  const stripped = base.replace(/\.(?:js|jsx|mjs|cjs)$/i, "")
  const candidates = [base, `${base}.ts`, `${base}.tsx`, `${stripped}.ts`, `${stripped}.tsx`, `${stripped}/index.ts`, `${stripped}/index.tsx`]
  for (const cand of candidates) {
    const code = readFile(cand)
    if (code !== undefined) return { path: cand, code }
  }
  return undefined
}

const defaultReadFile = (absPath: string): string | undefined => {
  if (!existsSync(absPath)) return undefined
  try {
    return readFileSync(absPath, "utf8")
  } catch {
    return undefined
  }
}

/** Walk local relative TS imports from an entry file into a cycle-free list of parsed `SourceFile`s. */
export const resolveCrossModuleUnit = (opts: CrossModuleOptions): ResolvedUnit => {
  const { ts, entryPath, entryCode, files, astCache } = opts
  const maxDepth = opts.maxDepth ?? 4
  const reader = opts.readFile ?? defaultReadFile
  const fileSet = files !== undefined ? new Set(files.keys()) : undefined
  const visited = new Set<string>([entryPath])
  const dependencies: TsSourceFile[] = []
  const unresolvedImports: string[] = []

  const entry = getCachedAst(ts, astCache, entryPath, entryCode)
  const tsPaths = loadTsPaths(entryPath, reader)
  const queue: { readonly sf: TsSourceFile; readonly depth: number }[] = [{ sf: entry, depth: 0 }]

  while (queue.length > 0) {
    const cur = queue.shift()!
    if (cur.depth >= maxDepth) continue
    for (const spec of collectSpecifiers(ts, cur.sf)) {
      let resolvedPath: string | undefined
      let resolvedCode: string | undefined
      if (!spec.startsWith(".")) {
        const hit = tryResolveAlias(spec, tsPaths, reader)
        if (hit !== undefined) {
          resolvedPath = hit.path
          resolvedCode = hit.code
        }
      } else if (files !== undefined && fileSet !== undefined) {
        const hit = resolveLocalTsImport(cur.sf.fileName, spec, fileSet)
        if (hit !== undefined) {
          resolvedPath = hit
          resolvedCode = files.get(hit)
        }
      } else {
        const hit = tryResolveOnDisk(cur.sf.fileName, spec, reader)
        if (hit !== undefined) {
          resolvedPath = hit.path
          resolvedCode = hit.code
        }
      }
      if (resolvedPath === undefined || resolvedCode === undefined) {
        unresolvedImports.push(spec)
        continue
      }
      if (visited.has(resolvedPath)) continue
      visited.add(resolvedPath)
      const depSf = getCachedAst(ts, astCache, resolvedPath, resolvedCode)
      dependencies.push(depSf)
      queue.push({ sf: depSf, depth: cur.depth + 1 })
    }
  }

  return { entry, dependencies, unresolvedImports }
}
