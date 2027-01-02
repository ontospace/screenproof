// Browser-safe lazy TypeScript AST parsing, caching, span, and local import resolution helpers.

import { parseSource } from "../lang/ts/client"
export type TsModule = typeof import("../lang/ts")
export type TsNode = import("../lang/ts").Node
export type TsSourceFile = import("../lang/ts").SourceFile
export type TsExpression = import("../lang/ts").Expression
export type TsStatement = import("../lang/ts").Statement

export interface AstSourceSpan {
  readonly line: number
  readonly column: number
  readonly endLine: number
  readonly endColumn: number
}

export interface AstCache {
  readonly get: (filePath: string, code: string) => Promise<import("../lang/ts").SourceFile>
  readonly has: (filePath: string, code: string) => boolean
  readonly clear: () => void
  readonly size: () => number
}

export type SharedAstCache = AstCache | Map<string, import("../lang/ts").SourceFile>

let cachedTs: TsModule | null | undefined

/** Load the compiler on first use. */
export const loadTypeScript = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const [ast, compiler] = await Promise.all([import("tsrs/ast"), import("../lang/ts")])
    const merged: TsModule = { ...ast, ...compiler }
    // The module loads without the native compiler. Start it here, so that a missing binary is reported once.
    await merged.compilerApi()
    cachedTs = merged
    return merged
  } catch {
    cachedTs = null
    return undefined
  }
}

/** Map a source file path to its TypeScript `ScriptKind`, including `.jsx` and `.mjs`/`.cjs`. */
export const getScriptKind = (ts: TsModule, filePath: string): import("../lang/ts").ScriptKind => {
  const lower = filePath.toLowerCase()
  if (lower.endsWith(".tsx")) return ts.ScriptKind.TSX
  if (lower.endsWith(".jsx")) return ts.ScriptKind.JSX
  if (lower.endsWith(".ts") || lower.endsWith(".mts") || lower.endsWith(".cts")) return ts.ScriptKind.TS
  if (lower.endsWith(".js") || lower.endsWith(".mjs") || lower.endsWith(".cjs")) return ts.ScriptKind.JS
  return ts.ScriptKind.TS
}

/** Parse a TypeScript/JavaScript/TSX/JSX file using `ScriptTarget.ES2024` and consistent `ScriptKind`. */
export const parseSourceFile = async (ts: TsModule, filePath: string, code: string): Promise<import("../lang/ts").SourceFile> => await parseSource(filePath, code)

/** Create an AST cache memoized by `(filePath, code)` so stale text is never reused. */
export const createAstCache = (ts: TsModule): AstCache => {
  // Parallel callers share one tree, because node identity matters to them.
  const entries = new Map<string, { readonly code: string; readonly sf: Promise<import("../lang/ts").SourceFile> }>()
  return {
    get: async (filePath, code) => {
      const hit = entries.get(filePath)
      if (hit !== undefined && hit.code === code) return await hit.sf
      const entry = { code, sf: parseSourceFile(ts, filePath, code) }
      entries.set(filePath, entry)
      try {
        return await entry.sf
      } catch (error) {
        if (entries.get(filePath) === entry) entries.delete(filePath)
        throw error
      }
    },
    has: (filePath, code) => {
      const hit = entries.get(filePath)
      return hit !== undefined && hit.code === code
    },
    clear: () => {
      entries.clear()
    },
    size: () => entries.size,
  }
}

/** Fetch or parse a `SourceFile` from either an `AstCache` or a plain `Map<string, SourceFile>`. */
export const getCachedAst = async (ts: TsModule, cache: SharedAstCache | undefined, filePath: string, code: string): Promise<import("../lang/ts").SourceFile> => {
  if (cache === undefined) return await parseSourceFile(ts, filePath, code)
  if (!(cache instanceof Map)) return await cache.get(filePath, code)
  const hit = cache.get(filePath)
  if (hit !== undefined && hit.text === code) return hit
  const sf = await parseSourceFile(ts, filePath, code)
  cache.set(filePath, sf)
  return sf
}

/** Iteratively unwrap parentheses, `as`, non-null `!`, and `satisfies` assertions. */
export const unwrapExpr = (ts: TsModule, expr: TsExpression): TsExpression => {
  const kinds = new Set([ts.SyntaxKind.ParenthesizedExpression, ts.SyntaxKind.AsExpression, ts.SyntaxKind.NonNullExpression, ts.SyntaxKind.SatisfiesExpression])
  let cur = expr
  while (kinds.has(cur.kind)) cur = (cur as import("../lang/ts").ParenthesizedExpression).expression
  return cur
}

/** Return the 1-indexed line number for an AST node or character offset. */
export const lineOf = (sf: import("../lang/ts").SourceFile, nodeOrPos: import("../lang/ts").Node | number): number => {
  const pos = typeof nodeOrPos === "number" ? nodeOrPos : nodeOrPos.getStart(sf)
  return sf.getLineAndCharacterOfPosition(pos).line + 1
}

/** Return true for non-test JS/TS/JSX/TSX source files. */
export const isCodeRel = (rel: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(rel) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(rel)

/** Return true for non-test TSX/JSX source files. */
export const isTsxRel = (rel: string): boolean => /\.(?:tsx|jsx)$/.test(rel) && !/\.(?:test|spec)\.[jt]sx$/.test(rel)

/** Return true for CSS stylesheet paths. */
export const isCssRel = (rel: string): boolean => /\.css$/i.test(rel)

const normalizeRel = (p: string): string => p.replaceAll("\\", "/").replace(/^\.\//, "")

const replaceExtCandidates = (base: string): readonly string[] => {
  const lower = base.toLowerCase()
  if (lower.endsWith(".js")) {
    const stem = base.slice(0, -3)
    return [base, `${stem}.ts`, `${stem}.tsx`, `${stem}.mts`, `${stem}.cts`]
  }
  if (lower.endsWith(".jsx")) {
    const stem = base.slice(0, -4)
    return [base, `${stem}.tsx`, `${stem}.ts`]
  }
  if (lower.endsWith(".mjs")) {
    const stem = base.slice(0, -4)
    return [base, `${stem}.mts`, `${stem}.ts`]
  }
  if (lower.endsWith(".cjs")) {
    const stem = base.slice(0, -4)
    return [base, `${stem}.cts`, `${stem}.ts`]
  }
  return [base, `${base}.ts`, `${base}.tsx`, `${base}.mts`, `${base}.cts`, `${base}.js`, `${base}.jsx`, `${base}.mjs`, `${base}.cjs`]
}

/** Resolve a relative TS/JS/JSX/TSX import specifier (including ESM `.js`->`.ts`/`.tsx` and index files). */
export const resolveLocalTsImport = (fromRel: string, specifier: string, fileSet: ReadonlySet<string>): string | undefined => {
  if (!specifier.startsWith(".")) return undefined
  const parts = normalizeRel(fromRel).split("/")
  parts.pop()
  for (const seg of specifier.split("/")) {
    if (seg === "." || seg.length === 0) continue
    if (seg === "..") {
      if (parts.length === 0) return undefined
      parts.pop()
    } else parts.push(seg)
  }
  const base = parts.join("/")
  const stripped = base.replace(/\.(?:js|jsx|mjs|cjs)$/i, "")
  const candidates = [
    ...replaceExtCandidates(base),
    `${stripped}/index.ts`,
    `${stripped}/index.tsx`,
    `${stripped}/index.mts`,
    `${stripped}/index.cts`,
    `${stripped}/index.js`,
    `${stripped}/index.jsx`,
  ]
  for (const candidate of candidates) {
    if (fileSet.has(candidate)) return candidate
  }
  return undefined
}
