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
      if (spec.startsWith(".")) out.push(spec)
    }
  }
  return out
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
  const queue: { readonly sf: TsSourceFile; readonly depth: number }[] = [{ sf: entry, depth: 0 }]

  while (queue.length > 0) {
    const cur = queue.shift()!
    if (cur.depth >= maxDepth) continue
    for (const spec of collectSpecifiers(ts, cur.sf)) {
      let resolvedPath: string | undefined
      let resolvedCode: string | undefined
      if (files !== undefined && fileSet !== undefined) {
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
