// Source locations, bindings and text edits shared by the autofix rules.
import { createRequire } from "node:module"
import type { ArrowFunction, CallExpression, Expression, FunctionExpression, Identifier, ImportDeclaration, Node, SourceFile, Symbol } from "typescript"
import { parseSourceFile, type TsModule, type TsNode } from "./ast-utils"
import type { DataflowProgram } from "./ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "./ts-dataflow/lib-source"

export type { TsExpression, TsModule, TsNode, TsSourceFile } from "./ast-utils"

export interface TextEdit {
  readonly start: number
  readonly end: number
  readonly replacement: string
}

export interface FixContext {
  readonly ts: TsModule
  readonly sf: SourceFile
  readonly program: DataflowProgram
  readonly allowedOrigins: readonly string[]
}

export interface FindingSite {
  readonly line: number
  readonly column?: number
}

const req = createRequire(import.meta.url)
let cachedTs: TsModule | null | undefined

/** Load TypeScript without an eager dependency for users of the receipt formatter. */
export const loadTypeScriptSync = (): TsModule | undefined => {
  if (cachedTs === undefined) {
    try {
      const mod = req("typescript") as TsModule & { readonly default?: TsModule }
      cachedTs = mod.default ?? mod
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== "MODULE_NOT_FOUND") throw error
      cachedTs = null
    }
  }
  return cachedTs ?? undefined
}

export const hasParseErrors = (sf: SourceFile): boolean => ((sf as SourceFile & { readonly parseDiagnostics?: readonly object[] }).parseDiagnostics?.length ?? 0) > 0

export const hasSyntaxErrors = (ts: TsModule, file: string, text: string): boolean => hasParseErrors(parseSourceFile(ts, file, text))

export const collectNodes = <T extends Node>(ctx: FixContext, root: Node, matches: (node: Node) => node is T): T[] => {
  const nodes: T[] = []
  const visit = (node: Node): void => {
    if (matches(node)) nodes.push(node)
    ctx.ts.forEachChild(node, visit)
  }
  visit(root)
  return nodes
}

/** Match a diagnostic against the start of the node the detector reports. */
export const atSite = (ctx: FixContext, node: Node, site: FindingSite): boolean => {
  const start = ctx.sf.getLineAndCharacterOfPosition(node.getStart(ctx.sf))
  return start.line + 1 === site.line && (site.column === undefined || start.character + 1 === site.column)
}

export const only = <T>(values: readonly T[]): T | undefined => (values.length === 1 ? values[0] : undefined)

export const uniqueAtSite = <T extends Node>(ctx: FixContext, site: FindingSite, matches: (node: Node) => node is T): T | undefined =>
  only(collectNodes(ctx, ctx.sf, matches).filter((node) => atSite(ctx, node, site)))

export const insert = (at: number, replacement: string): TextEdit => ({ start: at, end: at, replacement })

export const replaceNode = (ctx: FixContext, node: Node, replacement: string): TextEdit => ({
  start: node.getStart(ctx.sf),
  end: node.end,
  replacement,
})

export const applyTextEdits = (source: string, edits: readonly TextEdit[]): string => {
  const ordered = [...edits].sort((a, b) => a.start - b.start || a.end - b.end)
  let cursor = 0
  const pieces: string[] = []
  for (const edit of ordered) {
    pieces.push(source.slice(cursor, edit.start), edit.replacement)
    cursor = edit.end
  }
  pieces.push(source.slice(cursor))
  return pieces.join("")
}

/** Comments in source trivia intersecting a range that would be removed by a rewrite. */
export const hasCommentsBetween = (ctx: FixContext, start: number, end: number): boolean => {
  const scanner = ctx.ts.createScanner(ctx.ts.ScriptTarget.ES2024, false, ctx.ts.LanguageVariant.Standard, ctx.sf.text, undefined, start, end - start)
  for (let token = scanner.scan(); token !== ctx.ts.SyntaxKind.EndOfFileToken; token = scanner.scan()) {
    if (token === ctx.ts.SyntaxKind.SingleLineCommentTrivia || token === ctx.ts.SyntaxKind.MultiLineCommentTrivia) return true
  }
  return false
}

export const isBinding = (ctx: FixContext, name: Identifier, symbol: Symbol): boolean => {
  if (ctx.ts.isShorthandPropertyAssignment(name.parent) && name.parent.name === name) {
    return ctx.program.checker.getShorthandAssignmentValueSymbol(name.parent) === symbol
  }
  return ctx.program.checker.getSymbolAtLocation(name) === symbol
}

const isGlobalSymbol = (symbol: Symbol | undefined): boolean =>
  symbol === undefined || (symbol.declarations?.every((decl) => decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH) ?? false)

export const isGlobalIdentifier = (ctx: FixContext, node: TsNode, name: string): boolean =>
  ctx.ts.isIdentifier(node) && node.text === name && isGlobalSymbol(ctx.program.checker.getSymbolAtLocation(node)) && !hasMemberWrite(ctx, name)

export const globalNameIsAvailable = (ctx: FixContext, node: Node, name: string): boolean =>
  isGlobalSymbol(ctx.program.checker.resolveName(name, node, ctx.ts.SymbolFlags.Value, false))

const isWriteTarget = (ctx: FixContext, expr: Expression): boolean => {
  const { ts } = ctx
  const parent = expr.parent
  if (ts.isBinaryExpression(parent) && parent.left === expr) {
    const kind = parent.operatorToken.kind
    return kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment
  }
  if (ts.isDeleteExpression(parent)) return true
  if ((ts.isForInStatement(parent) || ts.isForOfStatement(parent)) && parent.initializer === expr) return true
  if (ts.isArrayLiteralExpression(parent) || ts.isParenthesizedExpression(parent) || ts.isSpreadElement(parent)) return isWriteTarget(ctx, parent)
  if ((ts.isPropertyAssignment(parent) && parent.initializer === expr) || (ts.isShorthandPropertyAssignment(parent) && parent.name === expr) || ts.isSpreadAssignment(parent)) {
    return ts.isObjectLiteralExpression(parent.parent) && isWriteTarget(ctx, parent.parent)
  }
  return (
    (ts.isPrefixUnaryExpression(parent) || ts.isPostfixUnaryExpression(parent)) &&
    (parent.operator === ts.SyntaxKind.PlusPlusToken || parent.operator === ts.SyntaxKind.MinusMinusToken)
  )
}

const writesTo = new WeakMap<SourceFile, Set<string>>()

/** Reject a native member assumption when a visible write replaces an API of that name. */
export const hasMemberWrite = (ctx: FixContext, member: string): boolean => {
  let names = writesTo.get(ctx.sf)
  if (names === undefined) {
    const { ts } = ctx
    const accesses = collectNodes(
      ctx,
      ctx.sf,
      (node): node is import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression =>
        ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)
    )
    names = new Set<string>()
    for (const node of accesses) {
      if (!isWriteTarget(ctx, node)) continue
      if (ts.isPropertyAccessExpression(node)) names.add(node.name.text)
      else if (ts.isStringLiteralLike(node.argumentExpression)) names.add(node.argumentExpression.text)
    }
    writesTo.set(ctx.sf, names)
  }
  return names.has(member)
}

export const isUnassignedBinding = (ctx: FixContext, symbol: Symbol): boolean =>
  collectNodes(ctx, ctx.sf, ctx.ts.isIdentifier).every((id) => !isBinding(ctx, id, symbol) || !isWriteTarget(ctx, id))

const enclosingImport = (ctx: FixContext, node: Node): ImportDeclaration | undefined => {
  let cur: Node | undefined = node
  while (cur && !ctx.ts.isImportDeclaration(cur)) cur = cur.parent
  return cur
}

const isReactImport = (ctx: FixContext, declaration: Node): boolean => {
  const statement = enclosingImport(ctx, declaration)
  return statement !== undefined && ctx.ts.isStringLiteral(statement.moduleSpecifier) && statement.moduleSpecifier.text === "react" && statement.importClause?.isTypeOnly !== true
}

/** Recognize named imports, their aliases, and default or namespace React imports. */
export const isReactCall = (ctx: FixContext, call: CallExpression, hook: string): boolean => {
  if (call.questionDotToken !== undefined) return false
  const { ts } = ctx
  const callee = call.expression
  if (ts.isIdentifier(callee)) {
    const declaration = ctx.program.checker.getSymbolAtLocation(callee)?.declarations?.[0]
    return (
      declaration !== undefined &&
      ts.isImportSpecifier(declaration) &&
      !declaration.isTypeOnly &&
      (declaration.propertyName ?? declaration.name).text === hook &&
      isReactImport(ctx, declaration)
    )
  }
  if (!ts.isPropertyAccessExpression(callee) || callee.questionDotToken !== undefined || callee.name.text !== hook || !ts.isIdentifier(callee.expression)) return false
  const declaration = ctx.program.checker.getSymbolAtLocation(callee.expression)?.declarations?.[0]
  return declaration !== undefined && (ts.isImportClause(declaration) || ts.isNamespaceImport(declaration)) && isReactImport(ctx, declaration) && !hasMemberWrite(ctx, hook)
}

export const isInlineFunction = (ts: TsModule, node: Node | undefined): node is ArrowFunction | FunctionExpression =>
  node !== undefined && (ts.isArrowFunction(node) || ts.isFunctionExpression(node))

export const isSynchronousCallback = (ts: TsModule, callback: ArrowFunction | FunctionExpression): boolean =>
  !callback.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.AsyncKeyword) && (!ts.isFunctionExpression(callback) || callback.asteriskToken === undefined)

export const freshName = (ctx: FixContext, stem: string): string => {
  const used = new Set(collectNodes(ctx, ctx.sf, ctx.ts.isIdentifier).map((name) => name.text))
  let name = stem
  for (let suffix = 2; used.has(name); suffix++) name = `${stem}${suffix}`
  return name
}

const horizontalPrefix = (text: string): string => /^[ \t]*/.exec(text)?.[0] ?? ""

/** Match the nearest existing line ending when adding a line. */
export const newlineNear = (ctx: FixContext, offset: number): string => {
  const line = ctx.sf.getLineAndCharacterOfPosition(offset).line
  const starts = ctx.sf.getLineStarts()
  const next = (starts[line + 1] ?? starts[line] ?? 0) - 1
  if (next < 0) return "\n"
  const char = ctx.sf.text[next]!
  return char === "\n" && ctx.sf.text[next - 1] === "\r" ? "\r\n" : char
}

/** Insert a final statement without replacing the block's comments, spacing, or line endings. */
export const appendStatement = (ctx: FixContext, block: import("typescript").Block, statement: string): TextEdit => {
  const text = ctx.sf.text
  const close = block.end - 1
  const line = ctx.sf.getLineAndCharacterOfPosition(close).line
  const lineStart = ctx.sf.getLineStarts()[line]!
  const beforeClose = text.slice(lineStart, close)
  const lastStmt = block.statements.at(-1)
  if (lastStmt !== undefined && beforeClose.trim() === "") {
    const lastStart = ctx.sf.getLineAndCharacterOfPosition(lastStmt.getStart(ctx.sf)).line
    const statementIndent = horizontalPrefix(text.slice(ctx.sf.getLineStarts()[lastStart]))
    return insert(lineStart, `${statementIndent}${statement}${newlineNear(ctx, close)}`)
  }
  const separator = lastStmt !== undefined && text[lastStmt.end - 1] !== ";" ? ";" : ""
  return insert(close, `${separator} ${statement} `)
}
