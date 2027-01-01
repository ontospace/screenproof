// Convert a closed batch of primitive React state changes to functional updates.
import { everyAsync } from "../lang/ts/async"
import type { CallExpression, Expression, Identifier, Node, Statement, Symbol } from "../lang/ts"
import { reactStateBinding, type StateBinding } from "./autofix-react-bindings"
import { collectNodes, freshName, isBinding, only, replaceNode, uniqueAtSite, type FindingSite, type FixContext, type TextEdit } from "./autofix-ast"

type PrimitiveState = "number" | "boolean"
type PrimitiveSetter = CallExpression & { readonly expression: Identifier }

const unparen = (ctx: FixContext, expression: Expression): Expression => {
  let node = expression
  while (ctx.ts.isParenthesizedExpression(node)) node = node.expression
  return node
}

const numberLiteral = (ctx: FixContext, node: Expression): boolean => {
  const { ts } = ctx
  return (
    ts.isNumericLiteral(node) ||
    (ts.isPrefixUnaryExpression(node) && (node.operator === ts.SyntaxKind.MinusToken || node.operator === ts.SyntaxKind.PlusToken) && ts.isNumericLiteral(node.operand))
  )
}

const primitiveKind = (ctx: FixContext, value: Expression): PrimitiveState | undefined => {
  const node = unparen(ctx, value)
  if (numberLiteral(ctx, node)) return "number"
  return node.kind === ctx.ts.SyntaxKind.TrueKeyword || node.kind === ctx.ts.SyntaxKind.FalseKeyword ? "boolean" : undefined
}

const relativeStateRead = async (ctx: FixContext, value: Expression, symbol: Symbol, kind: PrimitiveState): Promise<Identifier | undefined> => {
  const { ts } = ctx
  const expr = unparen(ctx, value)
  let read: Expression | undefined
  if (kind === "boolean" && ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) read = expr.operand
  if (
    kind === "number" &&
    ts.isBinaryExpression(expr) &&
    [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken].includes(expr.operatorToken.kind) &&
    numberLiteral(ctx, unparen(ctx, expr.right))
  )
    read = expr.left
  if (read === undefined) return undefined
  read = unparen(ctx, read)
  return ts.isIdentifier(read) && (await isBinding(ctx, read, symbol)) ? read : undefined
}

const setsPrimitive = async (ctx: FixContext, argument: Expression, state: StateBinding, kind: PrimitiveState): Promise<boolean> => {
  if (primitiveKind(ctx, argument) === kind || (await relativeStateRead(ctx, argument, state.stateSymbol, kind)) !== undefined) return true
  const node = unparen(ctx, argument)
  if (!ctx.ts.isArrowFunction(node) || ctx.ts.isBlock(node.body) || node.modifiers?.length) return false
  if (primitiveKind(ctx, node.body) === kind) return true
  const parameter = only(node.parameters)
  if (!parameter || !ctx.ts.isIdentifier(parameter.name) || parameter.initializer || parameter.dotDotDotToken) return false
  const symbol = await ctx.program.checker.getSymbolAtLocation(parameter.name)
  return symbol !== undefined && (await relativeStateRead(ctx, node.body, symbol, kind)) !== undefined
}

const isClosedPrimitiveSlot = async (ctx: FixContext, state: StateBinding, kind: PrimitiveState): Promise<boolean> =>
  await everyAsync(await collectNodes(ctx, ctx.sf, ctx.ts.isIdentifier), async (id) => {
    if (id === state.setter || !(await isBinding(ctx, id, state.setterSymbol))) return true
    const parent = id.parent
    if (!ctx.ts.isCallExpression(parent) || parent.questionDotToken || parent.expression !== id) return false
    const argument = only(parent.arguments)
    return argument !== undefined && (await setsPrimitive(ctx, argument, state, kind))
  })

const isStatementSetter = (ctx: FixContext, node: Node): node is PrimitiveSetter =>
  ctx.ts.isCallExpression(node) &&
  !node.questionDotToken &&
  ctx.ts.isIdentifier(node.expression) &&
  ctx.ts.isExpressionStatement(node.parent) &&
  node.parent.expression === node &&
  ctx.ts.isBlock(node.parent.parent)

const adjacentUpdater = async (ctx: FixContext, statement: Statement, state: StateBinding, kind: PrimitiveState, prev: string): Promise<TextEdit | undefined> => {
  if (!ctx.ts.isExpressionStatement(statement) || !isStatementSetter(ctx, statement.expression)) return undefined
  const call = statement.expression
  if (!(await isBinding(ctx, call.expression, state.setterSymbol))) return undefined
  const arg = only(call.arguments)
  if (arg === undefined) return undefined
  const read = await relativeStateRead(ctx, arg, state.stateSymbol, kind)
  if (read === undefined) return undefined
  const value = ctx.sf.text
  const prefix = value.slice(arg.getStart(ctx.sf), read.getStart(ctx.sf))
  const suffix = value.slice(read.end, arg.end)
  return replaceNode(ctx, arg, `(${prev}) => ${prefix}${prev}${suffix}`)
}

export const fixLostUpdates = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const call = await uniqueAtSite<PrimitiveSetter>(
    ctx,
    site,
    async (node): Promise<boolean> => isStatementSetter(ctx, node) && (await reactStateBinding(ctx, node.expression)) !== undefined
  )
  if (call === undefined) return []
  const state = await reactStateBinding(ctx, call.expression)
  const initial = state && only(state.initializer.arguments)
  const kind = initial && primitiveKind(ctx, initial)
  if (!kind || !state || !(await isClosedPrimitiveSlot(ctx, state, kind))) return []
  const block = call.parent.parent
  if (!ctx.ts.isBlock(block) || !ctx.ts.isExpressionStatement(call.parent)) return []
  const previous = await freshName(ctx, "prev")
  const edits: TextEdit[] = []
  for (let index = block.statements.indexOf(call.parent); index >= 0; index--) {
    const edit = await adjacentUpdater(ctx, block.statements[index]!, state, kind, previous)
    if (edit === undefined) break
    edits.unshift(edit)
  }
  return edits.length >= 2 ? edits : []
}
