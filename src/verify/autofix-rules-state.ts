// Convert a closed batch of primitive React state changes to functional updates.
import type { CallExpression, Expression, Identifier, Node, Statement, Symbol } from "typescript"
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

const relativeStateRead = (ctx: FixContext, value: Expression, symbol: Symbol, kind: PrimitiveState): Identifier | undefined => {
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
  return ts.isIdentifier(read) && isBinding(ctx, read, symbol) ? read : undefined
}

const setsPrimitive = (ctx: FixContext, argument: Expression, state: StateBinding, kind: PrimitiveState): boolean => {
  if (primitiveKind(ctx, argument) === kind || relativeStateRead(ctx, argument, state.stateSymbol, kind) !== undefined) return true
  const node = unparen(ctx, argument)
  if (!ctx.ts.isArrowFunction(node) || ctx.ts.isBlock(node.body) || node.modifiers?.length) return false
  if (primitiveKind(ctx, node.body) === kind) return true
  const parameter = only(node.parameters)
  if (!parameter || !ctx.ts.isIdentifier(parameter.name) || parameter.initializer || parameter.dotDotDotToken) return false
  const symbol = ctx.program.checker.getSymbolAtLocation(parameter.name)
  return symbol !== undefined && relativeStateRead(ctx, node.body, symbol, kind) !== undefined
}

const isClosedPrimitiveSlot = (ctx: FixContext, state: StateBinding, kind: PrimitiveState): boolean =>
  collectNodes(ctx, ctx.sf, ctx.ts.isIdentifier).every((id) => {
    if (id === state.setter || !isBinding(ctx, id, state.setterSymbol)) return true
    const parent = id.parent
    if (!ctx.ts.isCallExpression(parent) || parent.questionDotToken || parent.expression !== id) return false
    const argument = only(parent.arguments)
    return argument !== undefined && setsPrimitive(ctx, argument, state, kind)
  })

const isStatementSetter = (ctx: FixContext, node: Node): node is PrimitiveSetter =>
  ctx.ts.isCallExpression(node) &&
  !node.questionDotToken &&
  ctx.ts.isIdentifier(node.expression) &&
  ctx.ts.isExpressionStatement(node.parent) &&
  node.parent.expression === node &&
  ctx.ts.isBlock(node.parent.parent)

const adjacentUpdater = (ctx: FixContext, statement: Statement, state: StateBinding, kind: PrimitiveState, prev: string): TextEdit | undefined => {
  if (!ctx.ts.isExpressionStatement(statement) || !isStatementSetter(ctx, statement.expression)) return undefined
  const call = statement.expression
  if (!isBinding(ctx, call.expression, state.setterSymbol)) return undefined
  const arg = only(call.arguments)
  if (arg === undefined) return undefined
  const read = relativeStateRead(ctx, arg, state.stateSymbol, kind)
  if (read === undefined) return undefined
  const value = ctx.sf.text
  const prefix = value.slice(arg.getStart(ctx.sf), read.getStart(ctx.sf))
  const suffix = value.slice(read.end, arg.end)
  return replaceNode(ctx, arg, `(${prev}) => ${prefix}${prev}${suffix}`)
}

export const fixLostUpdates = (ctx: FixContext, site: FindingSite): TextEdit[] => {
  const call = uniqueAtSite(ctx, site, (node): node is PrimitiveSetter => isStatementSetter(ctx, node) && reactStateBinding(ctx, node.expression) !== undefined)
  if (call === undefined) return []
  const state = reactStateBinding(ctx, call.expression)
  const initial = state && only(state.initializer.arguments)
  const kind = initial && primitiveKind(ctx, initial)
  if (!kind || !state || !isClosedPrimitiveSlot(ctx, state, kind)) return []
  const block = call.parent.parent
  if (!ctx.ts.isBlock(block) || !ctx.ts.isExpressionStatement(call.parent)) return []
  const previous = freshName(ctx, "prev")
  const edits: TextEdit[] = []
  for (let index = block.statements.indexOf(call.parent); index >= 0; index--) {
    const edit = adjacentUpdater(ctx, block.statements[index]!, state, kind, previous)
    if (edit === undefined) break
    edits.unshift(edit)
  }
  return edits.length >= 2 ? edits : []
}
