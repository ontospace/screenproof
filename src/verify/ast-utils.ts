// lemmascript-exempt(io-adapter): Browser-safe lazy TypeScript AST parsing, caching, span, and local import resolution helpers.

export type TsModule = typeof import("typescript")
export type TsNode = import("typescript").Node
export type TsSourceFile = import("typescript").SourceFile
export type TsExpression = import("typescript").Expression
export type TsStatement = import("typescript").Statement

export interface AstSourceSpan {
  readonly line: number
  readonly column: number
  readonly endLine: number
  readonly endColumn: number
}

export interface AstCache {
  readonly get: (filePath: string, code: string) => import("typescript").SourceFile
  readonly has: (filePath: string, code: string) => boolean
  readonly clear: () => void
  readonly size: () => number
}

export type SharedAstCache = AstCache | Map<string, import("typescript").SourceFile>

let cachedTs: TsModule | null | undefined

/** Lazily load the optional `typescript` peer dependency (browser-safe, zero `node:*` imports). */
export const loadTypeScript = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    const resolved = (mod as { readonly default?: TsModule }).default ?? mod
    cachedTs = resolved
    return resolved
  } catch {
    cachedTs = null
    return undefined
  }
}

/** Map a source file path to its TypeScript `ScriptKind`, including `.jsx` and `.mjs`/`.cjs`. */
export const getScriptKind = (ts: TsModule, filePath: string): import("typescript").ScriptKind => {
  const lower = filePath.toLowerCase()
  if (lower.endsWith(".tsx")) return ts.ScriptKind.TSX
  if (lower.endsWith(".jsx")) return ts.ScriptKind.JSX
  if (lower.endsWith(".ts") || lower.endsWith(".mts") || lower.endsWith(".cts")) return ts.ScriptKind.TS
  if (lower.endsWith(".js") || lower.endsWith(".mjs") || lower.endsWith(".cjs")) return ts.ScriptKind.JS
  return ts.ScriptKind.TS
}

/** Parse a TypeScript/JavaScript/TSX/JSX file using `ScriptTarget.ES2024` and consistent `ScriptKind`. */
export const parseSourceFile = (ts: TsModule, filePath: string, code: string): import("typescript").SourceFile =>
  ts.createSourceFile(filePath, code, ts.ScriptTarget.ES2024, true, getScriptKind(ts, filePath))

/** Create an AST cache memoized by `(filePath, code)` so stale text is never reused. */
export const createAstCache = (ts: TsModule): AstCache => {
  const entries = new Map<string, { readonly code: string; readonly sf: import("typescript").SourceFile }>()
  return {
    get: (filePath, code) => {
      const hit = entries.get(filePath)
      if (hit !== undefined && hit.code === code) return hit.sf
      const sf = parseSourceFile(ts, filePath, code)
      entries.set(filePath, { code, sf })
      return sf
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
export const getCachedAst = (ts: TsModule, cache: SharedAstCache | undefined, filePath: string, code: string): import("typescript").SourceFile => {
  if (cache === undefined) return parseSourceFile(ts, filePath, code)
  if (!(cache instanceof Map)) return cache.get(filePath, code)
  const hit = cache.get(filePath)
  if (hit !== undefined && hit.text === code) return hit
  const sf = parseSourceFile(ts, filePath, code)
  cache.set(filePath, sf)
  return sf
}

/** Iteratively unwrap parentheses, `as`, non-null `!`, and `satisfies` assertions. */
export const unwrapExpr = (ts: TsModule, expr: TsExpression): TsExpression => {
  const kinds = new Set([ts.SyntaxKind.ParenthesizedExpression, ts.SyntaxKind.AsExpression, ts.SyntaxKind.NonNullExpression, ts.SyntaxKind.SatisfiesExpression])
  let cur = expr
  while (kinds.has(cur.kind)) cur = (cur as import("typescript").ParenthesizedExpression).expression
  return cur
}

/** Return the 1-indexed line number for an AST node or character offset. */
export const lineOf = (sf: import("typescript").SourceFile, nodeOrPos: import("typescript").Node | number): number => {
  const pos = typeof nodeOrPos === "number" ? nodeOrPos : nodeOrPos.getStart(sf)
  return sf.getLineAndCharacterOfPosition(pos).line + 1
}

/** Return the 1-indexed start/end line and column span for an AST node. */
export const spanOf = (sf: import("typescript").SourceFile, node: import("typescript").Node): AstSourceSpan => {
  const start = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  const end = sf.getLineAndCharacterOfPosition(node.getEnd())
  return { line: start.line + 1, column: start.character + 1, endLine: end.line + 1, endColumn: end.character + 1 }
}

/** Return true for non-test JS/TS/JSX/TSX source files. */
export const isCodeRel = (rel: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(rel) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(rel)

/** Return true for non-test TSX/JSX source files. */
export const isTsxRel = (rel: string): boolean => /\.(?:tsx|jsx)$/.test(rel) && !/\.(?:test|spec)\.[jt]sx$/.test(rel)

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
    if (seg === "..") parts.pop()
    else parts.push(seg)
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
