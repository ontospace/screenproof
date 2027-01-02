// Repairs that enforce an already declared policy without inventing one.
import type { ArrowFunction, BinaryExpression, CallExpression, Expression, FunctionExpression, Identifier, Node, Statement } from "../lang/ts"
import { checkOriginGuard, type OriginGuardSpec } from "../check/postmessage/index"
import { parseSourceFile, unwrapExpr } from "./ast-utils"
import { extractCrossOriginFromSource } from "./cross-origin/extract"
import {
  applyTextEdits,
  atSite,
  collectNodes,
  hasCommentsBetween,
  insert,
  isBinding,
  isGlobalIdentifier,
  isInlineFunction,
  only,
  replaceNode,
  uniqueAtSite,
  type FindingSite,
  type FixContext,
  type TextEdit,
} from "./autofix-ast"
import type { ReceiptFinding } from "../receipt"

const isMessageRegistration = async (ctx: FixContext, call: CallExpression): Promise<boolean> => {
  if (call.questionDotToken !== undefined) return false
  const callee = call.expression
  if (await isGlobalIdentifier(ctx, callee, "addEventListener")) return true
  return (
    ctx.ts.isPropertyAccessExpression(callee) && !callee.questionDotToken && callee.name.text === "addEventListener" && (await isGlobalIdentifier(ctx, callee.expression, "window"))
  )
}

const messageHandlerAt = async (ctx: FixContext, site: FindingSite): Promise<ArrowFunction | FunctionExpression | undefined> => {
  const candidates: (ArrowFunction | FunctionExpression)[] = []
  for (const call of await collectNodes(ctx, ctx.sf, ctx.ts.isCallExpression)) {
    const [event, callback] = call.arguments
    if (
      event &&
      ctx.ts.isStringLiteral(event) &&
      event.text === "message" &&
      isInlineFunction(ctx.ts, callback) &&
      atSite(ctx, callback, site) &&
      (await isMessageRegistration(ctx, call))
    ) {
      candidates.push(callback)
    }
  }
  return only(candidates)
}

const canonicalOrigin = (value: string): boolean => {
  const parsed = URL.parse(value)
  return parsed !== null && parsed.origin === value && (parsed.protocol === "https:" || parsed.protocol === "http:")
}

const guardCall = async (ctx: FixContext, callback: ArrowFunction | FunctionExpression): Promise<CallExpression | undefined> => {
  const { ts } = ctx
  if (!ts.isBlock(callback.body)) return undefined
  const parameter = callback.parameters[0]
  if (!parameter || !ts.isIdentifier(parameter.name) || parameter.initializer !== undefined || parameter.dotDotDotToken !== undefined) return undefined
  const symbol = await ctx.program.checker.getSymbolAtLocation(parameter.name)
  if (symbol === undefined) return undefined
  const gate = callback.body.statements[0]
  if (!gate || !ts.isIfStatement(gate) || gate.elseStatement !== undefined) return undefined
  let condition = unwrapExpr(ts, gate.expression)
  if (ts.isPrefixUnaryExpression(condition) && condition.operator === ts.SyntaxKind.ExclamationToken) {
    const exits = ts.isBlock(gate.thenStatement) ? only(gate.thenStatement.statements) : gate.thenStatement
    if (!exits || !ts.isReturnStatement(exits) || exits.expression !== undefined) return undefined
    condition = unwrapExpr(ts, condition.operand)
  } else if (callback.body.statements.length !== 1) {
    return undefined
  }
  if (!ts.isCallExpression(condition) || condition.questionDotToken || !ts.isPropertyAccessExpression(condition.expression)) return undefined
  const callee = condition.expression
  if (callee.questionDotToken || !["startsWith", "includes"].includes(callee.name.text)) return undefined
  const origin = callee.expression
  return ts.isPropertyAccessExpression(origin) &&
    !origin.questionDotToken &&
    origin.name.text === "origin" &&
    ts.isIdentifier(origin.expression) &&
    (await isBinding(ctx, origin.expression, symbol))
    ? condition
    : undefined
}

const guardAt = async (ctx: FixContext, source: import("../lang/ts").SourceFile, line: number): Promise<OriginGuardSpec | undefined> => {
  const extracted = (await extractCrossOriginFromSource(ctx.ts, source.fileName, source.text, source)).guards
  return only(extracted.filter((guard) => guard.location === `${source.fileName}:${line}`))?.spec
}

/** Recheck the exact incoming origin guard with the configured DFA allowlist. */
export const fixPostMessageOrigin = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  if (ctx.allowedOrigins.length === 0 || !ctx.allowedOrigins.every(canonicalOrigin)) return []
  const callback = await messageHandlerAt(ctx, site)
  const call = callback && (await guardCall(ctx, callback))
  if (call === undefined || !ctx.ts.isPropertyAccessExpression(call.expression)) return []
  const arg = only(call.arguments)
  if (!arg || !ctx.ts.isStringLiteralLike(arg) || !canonicalOrigin(arg.text) || !ctx.allowedOrigins.includes(arg.text)) return []
  const receiver = call.expression.expression
  if (hasCommentsBetween(ctx, receiver.end, arg.getStart(ctx.sf)) || hasCommentsBetween(ctx, arg.end, call.end)) return []
  const original = await guardAt(ctx, ctx.sf, site.line)
  if (original?.kind !== "startsWith" && original?.kind !== "includes") return []
  if (ctx.allowedOrigins.some((origin) => origin !== arg.text && (original.kind === "startsWith" ? origin.startsWith(arg.text) : origin.includes(arg.text)))) return []
  if (checkOriginGuard(original, ctx.allowedOrigins).status !== "refuted") return []
  const edit = replaceNode(ctx, call, `(${receiver.getText(ctx.sf)} === ${arg.getText(ctx.sf)})`)
  const next = await parseSourceFile(ctx.ts, ctx.sf.fileName, applyTextEdits(ctx.sf.text, [edit]))
  const updated = await guardAt(ctx, next, site.line)
  return updated?.kind === "exact" && updated.value === arg.text && checkOriginGuard(updated, ctx.allowedOrigins).status === "proved" ? [edit] : []
}

const blockedKeys = ["__proto__", "constructor", "prototype"] as const

type BracketWrite = BinaryExpression & {
  readonly left: import("../lang/ts").ElementAccessExpression & {
    readonly expression: Identifier
    readonly argumentExpression: Identifier
  }
}

const bracketWrite = (ctx: FixContext, node: Node): node is BracketWrite =>
  ctx.ts.isBinaryExpression(node) &&
  node.operatorToken.kind === ctx.ts.SyntaxKind.EqualsToken &&
  ctx.ts.isElementAccessExpression(node.left) &&
  ctx.ts.isIdentifier(node.left.expression) &&
  ctx.ts.isIdentifier(node.left.argumentExpression)

const loopStringKey = async (ctx: FixContext, key: Identifier, statement: Statement): Promise<boolean> => {
  const { ts } = ctx
  const decl = (await ctx.program.checker.getSymbolAtLocation(key))?.valueDeclaration
  if (!decl || !ts.isVariableDeclaration(decl) || !ts.isVariableDeclarationList(decl.parent) || (decl.parent.flags & ts.NodeFlags.Const) === 0) return false
  const loop = decl.parent.parent
  if ((!ts.isForInStatement(loop) && !ts.isForOfStatement(loop)) || statement.getStart(ctx.sf) < loop.statement.getStart(ctx.sf) || statement.end > loop.statement.end) return false
  if (ts.isForInStatement(loop)) return true
  const expr = unwrapExpr(ts, loop.expression)
  return (
    !loop.awaitModifier &&
    ts.isCallExpression(expr) &&
    !expr.questionDotToken &&
    ts.isPropertyAccessExpression(expr.expression) &&
    !expr.expression.questionDotToken &&
    expr.expression.name.text === "keys" &&
    (await isGlobalIdentifier(ctx, expr.expression.expression, "Object"))
  )
}

const stringGuard = async (ctx: FixContext, expression: Expression, key: Identifier): Promise<boolean> => {
  const { ts } = ctx
  const inner = unwrapExpr(ts, expression)
  if (!ts.isBinaryExpression(inner) || inner.operatorToken.kind !== ts.SyntaxKind.EqualsEqualsEqualsToken) return false
  const symbol = await ctx.program.checker.getSymbolAtLocation(key)
  return (
    symbol !== undefined &&
    ts.isTypeOfExpression(inner.left) &&
    ts.isIdentifier(inner.left.expression) &&
    (await isBinding(ctx, inner.left.expression, symbol)) &&
    ts.isStringLiteral(inner.right) &&
    inner.right.text === "string"
  )
}

const hasImmediateStringGuard = async (ctx: FixContext, statement: Statement, key: Identifier): Promise<boolean> => {
  const { ts } = ctx
  const block = statement.parent
  if (!ts.isBlock(block) || block.statements[0] !== statement) return false
  const branch = block.parent
  return ts.isIfStatement(branch) && branch.thenStatement === block && (await stringGuard(ctx, branch.expression, key))
}

const guardKeys = async (ctx: FixContext, expr: Expression, key: Identifier): Promise<string[]> => {
  const { ts } = ctx
  const symbol = await ctx.program.checker.getSymbolAtLocation(key)
  const inner = unwrapExpr(ts, expr)
  if (!symbol || !ts.isBinaryExpression(inner)) return []
  if (inner.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return [...(await guardKeys(ctx, inner.left, key)), ...(await guardKeys(ctx, inner.right, key))]
  if (inner.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsEqualsToken || !ts.isIdentifier(inner.left) || !(await isBinding(ctx, inner.left, symbol))) return []
  return ts.isStringLiteral(inner.right) ? [inner.right.text] : []
}

const insideGeneratedGuard = async (ctx: FixContext, statement: Statement, key: Identifier): Promise<boolean> => {
  const block = statement.parent
  const parent = block.parent
  if (!ctx.ts.isIfStatement(parent) || parent.thenStatement !== block) return false
  const excluded = await guardKeys(ctx, parent.expression, key)
  return blockedKeys.every((name) => excluded.includes(name))
}

const initializedParameter = async (ctx: FixContext, name: Identifier, use: Node): Promise<boolean> => {
  const declaration = (await ctx.program.checker.getSymbolAtLocation(name))?.valueDeclaration
  if (!declaration || !ctx.ts.isParameter(declaration) || !("body" in declaration.parent)) return false
  const body = declaration.parent.body as Node | undefined
  return body !== undefined && body.pos <= use.pos && use.end <= body.end
}

const harmlessValue = async (ctx: FixContext, expression: Expression): Promise<boolean> => {
  const { ts } = ctx
  const inner = unwrapExpr(ts, expression)
  return (
    ts.isStringLiteralLike(inner) ||
    ts.isNumericLiteral(inner) ||
    inner.kind === ts.SyntaxKind.TrueKeyword ||
    inner.kind === ts.SyntaxKind.FalseKeyword ||
    inner.kind === ts.SyntaxKind.NullKeyword ||
    (ts.isIdentifier(inner) && (await initializedParameter(ctx, inner, expression)))
  )
}

/** Keep control flow intact and exclude reserved keys around this assignment only. */
export const fixPrototypeWrite = async (ctx: FixContext, site: FindingSite, finding: ReceiptFinding): Promise<TextEdit[]> => {
  const write = await uniqueAtSite(ctx, site, (node): node is BracketWrite => bracketWrite(ctx, node))
  if (!write || !ctx.ts.isExpressionStatement(write.parent) || !ctx.ts.isBlock(write.parent.parent) || !(await harmlessValue(ctx, write.right))) return []
  const statement = write.parent
  const { argumentExpression: key, expression: target } = write.left
  const targetText = target.getText(ctx.sf)
  const keyText = key.getText(ctx.sf)
  if (typeof finding.message !== "string" || !finding.message.startsWith(`Dynamic write "${targetText}[${keyText}] = ..."`)) return []
  if ((!(await loopStringKey(ctx, key, statement)) && !(await hasImmediateStringGuard(ctx, statement, key))) || (await insideGeneratedGuard(ctx, statement, key))) return []
  if (!(await initializedParameter(ctx, target, write))) return []
  const condition = blockedKeys.map((name) => `${keyText} !== "${name}"`).join(" && ")
  return [insert(statement.getStart(ctx.sf), `if (${condition}) { `), insert(statement.end, " }")]
}
