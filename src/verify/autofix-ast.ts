// lemmascript-exempt(io-adapter): Synchronous TypeScript AST helpers, edit validation, and syntax verification for Screenproof autofixes.
import { createRequire } from "node:module"
import { parseSourceFile, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"

export type { TsExpression, TsModule, TsNode, TsSourceFile }

export interface TextEdit {
  readonly start: number
  readonly end: number
  readonly replacement: string
  readonly code: string
  readonly line: number
}

export interface FixContext {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly code: string
  readonly file: string
}

interface WithParseDiagnostics {
  readonly parseDiagnostics?: readonly object[]
}

const req = createRequire(import.meta.url)
let cachedTs: TsModule | null | undefined

const resolveTsModule = (): TsModule | undefined => {
  try {
    const mod = req("typescript") as TsModule & { readonly default?: TsModule }
    return mod.default ?? mod
  } catch {
    return undefined
  }
}

/** Synchronously load the optional `typescript` peer dependency without failing at import time. */
export const loadTypeScriptSync = (): TsModule | undefined => {
  if (cachedTs !== undefined) return cachedTs ?? undefined
  const resolved = resolveTsModule()
  cachedTs = resolved ?? null
  return resolved
}

/** Parse a file and return true when TypeScript reports any syntactic diagnostics. */
export const hasSyntaxErrors = (ts: TsModule, fileName: string, code: string): boolean => {
  const sf = parseSourceFile(ts, fileName, code)
  const withDiags = sf as TsSourceFile & WithParseDiagnostics
  return (withDiags.parseDiagnostics?.length ?? 0) > 0
}

/** Return the 1-indexed line number for a character offset. */
export const lineAtOffset = (sf: TsSourceFile, offset: number): number => sf.getLineAndCharacterOfPosition(offset).line + 1

/** Return the 1-indexed start and end line numbers for an AST node. */
export const nodeLineSpan = (sf: TsSourceFile, node: TsNode): readonly [number, number] => {
  const start = sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
  const end = sf.getLineAndCharacterOfPosition(node.getEnd()).line + 1
  return [start, end]
}

/** Return true when `line` falls inside the node's 1-indexed line span. */
export const nodeCoversLine = (sf: TsSourceFile, node: TsNode, line: number): boolean => {
  const [start, end] = nodeLineSpan(sf, node)
  return line >= start && line <= end
}

/** Return the character offset of the start of the line containing `pos`. */
export const lineStartOf = (code: string, pos: number): number => {
  const idx = code.lastIndexOf("\n", Math.max(0, pos - 1))
  return idx + 1
}

/** Return the character offset of the end of the line containing `pos` (excluding line break). */
export const lineEndOf = (code: string, pos: number): number => {
  const idx = code.indexOf("\n", pos)
  const rawEnd = idx === -1 ? code.length : idx
  return rawEnd > 0 && code[rawEnd - 1] === "\r" ? rawEnd - 1 : rawEnd
}

/** Return leading spaces/tabs of the line containing `pos`. */
export const indentAt = (code: string, pos: number): string => {
  const start = lineStartOf(code, pos)
  const match = /^[ \t]*/.exec(code.slice(start))
  return match?.[0] ?? ""
}

const overlapsPrev = (prev: TextEdit | undefined, edit: TextEdit, cursor: number): boolean => {
  if (edit.start < cursor) return true
  if (prev === undefined) return false
  return prev.start === edit.start && prev.end === edit.end
}

/** Sort edits ascending and discard any overlapping or duplicate edit after the first kept edit. */
export const dedupeNonOverlappingEdits = (edits: readonly TextEdit[]): TextEdit[] => {
  const sorted = [...edits].sort((a, b) => a.start - b.start || a.end - b.end)
  const kept: TextEdit[] = []
  let cursor = -1
  for (const edit of sorted) {
    if (overlapsPrev(kept[kept.length - 1], edit, cursor)) continue
    kept.push(edit)
    cursor = Math.max(edit.end, edit.start)
  }
  return kept
}

/** Apply non-overlapping text edits in reverse order. */
export const applyTextEdits = (code: string, edits: readonly TextEdit[]): string => {
  const ordered = dedupeNonOverlappingEdits(edits).sort((a, b) => b.start - a.start || b.end - a.end)
  let out = code
  for (const edit of ordered) {
    out = `${out.slice(0, edit.start)}${edit.replacement}${out.slice(edit.end)}`
  }
  return out
}

/** Extract the affected line slice before and after a single edit. */
export const editLinePreview = (code: string, edit: TextEdit): { readonly before: string; readonly after: string } => {
  const start = lineStartOf(code, edit.start)
  const end = lineEndOf(code, edit.end)
  const before = code.slice(start, end)
  const after = `${code.slice(start, edit.start)}${edit.replacement}${code.slice(edit.end, end)}`
  return { before, after }
}

/** Return string text if `expr` (after unwrapping) is a string literal or no-substitution template literal. */
export const getStaticStringText = (ts: TsModule, expr: TsExpression | undefined): string | undefined => {
  if (expr === undefined) return undefined
  const inner = unwrapExpr(ts, expr)
  return ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner) ? inner.text : undefined
}

/** Return quote character used by a literal expression, defaulting to double quotes. */
export const literalQuote = (raw: string): '"' | "'" => (raw.startsWith("'") ? "'" : '"')

/** Return true when `node` contains a call to `.preventDefault()`. */
export const containsPreventDefaultCall = (ts: TsModule, root: TsNode): boolean => {
  let found = false
  const visit = (node: TsNode): void => {
    if (found) return
    if (isPreventDefaultCall(ts, node)) {
      found = true
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(root)
  return found
}

const isPreventDefaultCall = (ts: TsModule, node: TsNode): boolean =>
  ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "preventDefault"

/** Find the body of a local variable arrow/function declaration or function declaration by name. */
export const findLocalFunctionBody = (ctx: FixContext, name: string): TsNode | undefined => {
  let found: TsNode | undefined
  const visit = (node: TsNode): void => {
    if (found !== undefined) return
    const body = matchLocalFnBody(ctx.ts, node, name)
    if (body !== undefined) {
      found = body
      return
    }
    ctx.ts.forEachChild(node, visit)
  }
  visit(ctx.sf)
  return found
}

const matchVarFnBody = (ts: TsModule, node: TsNode, name: string): TsNode | undefined => {
  if (!ts.isVariableDeclaration(node) || !ts.isIdentifier(node.name)) return undefined
  return node.name.text === name ? fnInitBody(ts, node.initializer) : undefined
}

const matchLocalFnBody = (ts: TsModule, node: TsNode, name: string): TsNode | undefined => {
  if (ts.isFunctionDeclaration(node)) return node.name?.text === name ? node.body : undefined
  return matchVarFnBody(ts, node, name)
}

const fnInitBody = (ts: TsModule, init: TsExpression | undefined): TsNode | undefined => {
  if (init === undefined) return undefined
  const inner = unwrapExpr(ts, init)
  return ts.isArrowFunction(inner) || ts.isFunctionExpression(inner) ? inner.body : undefined
}

/** Walk up parent pointers to find the nearest matching ancestor node. */
export const findAncestor = <T extends TsNode>(node: TsNode, predicate: (cur: TsNode) => cur is T): T | undefined => {
  let cur: TsNode | undefined = node
  while (cur !== undefined) {
    if (predicate(cur)) return cur
    cur = cur.parent
  }
  return undefined
}

/** Find all AST nodes matching `predicate` in source order. */
export const collectNodes = <T extends TsNode>(ts: TsModule, root: TsNode, predicate: (node: TsNode) => node is T): T[] => {
  const out: T[] = []
  const visit = (node: TsNode): void => {
    if (predicate(node)) out.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return out
}

/** Find the innermost node matching `predicate` whose span covers `line`. */
export const findInnermostAtLine = <T extends TsNode>(ctx: FixContext, line: number, predicate: (node: TsNode) => node is T): T | undefined => {
  const matches = collectNodes(ctx.ts, ctx.sf, predicate).filter((n) => nodeCoversLine(ctx.sf, n, line))
  matches.sort((a, b) => a.getEnd() - a.getStart(ctx.sf) - (b.getEnd() - b.getStart(ctx.sf)))
  return matches[0]
}

const isBlockChildStmt = (ts: TsModule, cur: TsNode, parent: TsNode | undefined): boolean => parent !== undefined && ts.isBlock(parent) && ts.isStatement(cur)

/** Find a statement directly inside a Block enclosing `node`. */
export const findEnclosingBlockStmt = (ts: TsModule, node: TsNode): import("typescript").Statement | undefined => {
  let cur: TsNode | undefined = node
  while (cur !== undefined) {
    const parent: TsNode | undefined = cur.parent
    if (isBlockChildStmt(ts, cur, parent)) return cur as import("typescript").Statement
    cur = parent
  }
  return undefined
}

/** Return true when `node` is a function-like node introducing a new scope. */
export const isFunctionLikeNode = (ts: TsModule, node: TsNode): boolean =>
  ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)

/** Return true when `name` is declared or used as an identifier inside `root`. */
export const hasIdentifierNamed = (ts: TsModule, root: TsNode, name: string): boolean => {
  let found = false
  const visit = (node: TsNode): void => {
    if (found) return
    if (ts.isIdentifier(node) && node.text === name) {
      found = true
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(root)
  return found
}

/** Return true when a React `useEffect` call wraps the given call expression. */
export const isUseEffectCall = (ts: TsModule, node: TsNode): node is import("typescript").CallExpression => {
  if (!ts.isCallExpression(node)) return false
  const expr = node.expression
  if (ts.isIdentifier(expr)) return expr.text === "useEffect"
  return ts.isPropertyAccessExpression(expr) && expr.name.text === "useEffect"
}

/** Re-export `unwrapExpr` for convenience inside autofix rule modules. */
export { unwrapExpr }
