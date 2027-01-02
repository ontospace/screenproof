// A listener can become passive only when the registration and callback are understood.
import { everyAsync } from "../lang/ts/async"
import type { ArrowFunction, CallExpression, Expression, FunctionExpression, Identifier, Node, PropertyAccessExpression, Symbol, TypeReferenceNode } from "../lang/ts"
import { unwrapExpr } from "./ast-utils"
import {
  insert,
  hasMemberWrite,
  isBinding,
  isGlobalIdentifier,
  isInlineFunction,
  isSynchronousCallback,
  isUnassignedBinding,
  replaceNode,
  uniqueAtSite,
  type FindingSite,
  type FixContext,
  type TextEdit,
} from "./autofix-ast"
import { cancelableScroll } from "./deep/jank/browser-schedule"

const nativeTargetTypes = new Set(["Element", "HTMLElement", "HTMLDivElement", "HTMLCanvasElement", "Document", "Window"])

const isNativeTargetAnnotation = async (ctx: FixContext, type: TypeReferenceNode): Promise<boolean> =>
  ctx.ts.isIdentifier(type.typeName) && nativeTargetTypes.has(type.typeName.text) && (await isGlobalIdentifier(ctx, type.typeName, type.typeName.text))

const nativeTarget = async (ctx: FixContext, expression: Expression, visited = new Set<Node>()): Promise<boolean> => {
  const { ts } = ctx
  const inner = unwrapExpr(ts, expression)
  if (visited.has(inner)) return false
  visited.add(inner)
  if ((await isGlobalIdentifier(ctx, inner, "window")) || (await isGlobalIdentifier(ctx, inner, "document"))) return true
  if (ts.isPropertyAccessExpression(inner) && !inner.questionDotToken) return inner.name.text === "body" && (await isGlobalIdentifier(ctx, inner.expression, "document"))
  if (ts.isCallExpression(inner) && !inner.questionDotToken)
    return (
      ts.isPropertyAccessExpression(inner.expression) &&
      !inner.expression.questionDotToken &&
      ["createElement", "getElementById", "querySelector"].includes(inner.expression.name.text) &&
      !(await hasMemberWrite(ctx, inner.expression.name.text)) &&
      (await isGlobalIdentifier(ctx, inner.expression.expression, "document"))
    )
  if (!ts.isIdentifier(inner)) return false
  const symbol = await ctx.program.checker.getSymbolAtLocation(inner)
  const decl = symbol?.valueDeclaration
  if (!symbol || !decl) return false
  if (ts.isParameter(decl))
    return decl.type !== undefined && ts.isTypeReferenceNode(decl.type) && (await isNativeTargetAnnotation(ctx, decl.type)) && (await isUnassignedBinding(ctx, symbol))
  return ts.isVariableDeclaration(decl) && (decl.parent.flags & ts.NodeFlags.Const) !== 0 && decl.initializer !== undefined && (await nativeTarget(ctx, decl.initializer, visited))
}

const listenerCall = (ctx: FixContext, node: Node): node is CallExpression & { readonly expression: PropertyAccessExpression } =>
  ctx.ts.isCallExpression(node) && ctx.ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "addEventListener"

const callbackFor = async (ctx: FixContext, arg: Expression): Promise<ArrowFunction | FunctionExpression | undefined> => {
  const inner = unwrapExpr(ctx.ts, arg)
  if (isInlineFunction(ctx.ts, inner)) return inner
  if (!ctx.ts.isIdentifier(inner)) return undefined
  const declaration = (await ctx.program.checker.getSymbolAtLocation(inner))?.valueDeclaration
  if (!declaration || !ctx.ts.isVariableDeclaration(declaration) || (declaration.parent.flags & ctx.ts.NodeFlags.Const) === 0) return undefined
  const init = declaration.initializer
  return isInlineFunction(ctx.ts, init) ? init : undefined
}

const eventScalars = new Set(["type", "timeStamp", "deltaX", "deltaY", "deltaZ", "deltaMode", "ctrlKey", "shiftKey", "metaKey", "altKey"])

const primitive = (ctx: FixContext, node: Expression): boolean =>
  ctx.ts.isStringLiteralLike(node) ||
  ctx.ts.isNumericLiteral(node) ||
  node.kind === ctx.ts.SyntaxKind.TrueKeyword ||
  node.kind === ctx.ts.SyntaxKind.FalseKeyword ||
  node.kind === ctx.ts.SyntaxKind.NullKeyword

const passiveArg = async (ctx: FixContext, arg: Expression, event: Symbol | undefined): Promise<boolean> => {
  const inner = unwrapExpr(ctx.ts, arg)
  if (primitive(ctx, inner)) return true
  return (
    event !== undefined &&
    ctx.ts.isPropertyAccessExpression(inner) &&
    ctx.ts.isIdentifier(inner.expression) &&
    (await isBinding(ctx, inner.expression, event)) &&
    eventScalars.has(inner.name.text)
  )
}

const passiveExpression = async (ctx: FixContext, expression: Expression, event: Symbol | undefined): Promise<boolean> => {
  const expr = unwrapExpr(ctx.ts, expression)
  if (await passiveArg(ctx, expr, event)) return true
  if (!ctx.ts.isCallExpression(expr) || !ctx.ts.isPropertyAccessExpression(expr.expression)) return false
  const callee = expr.expression
  return (
    ["debug", "info", "log", "warn", "error"].includes(callee.name.text) &&
    (await isGlobalIdentifier(ctx, callee.expression, "console")) &&
    !(await hasMemberWrite(ctx, callee.name.text)) &&
    (await everyAsync(expr.arguments, async (arg) => await passiveArg(ctx, arg, event)))
  )
}

const callbackCannotCancel = async (ctx: FixContext, argument: Expression): Promise<boolean> => {
  const callback = await callbackFor(ctx, argument)
  if (!callback || !isSynchronousCallback(ctx.ts, callback) || callback.parameters.length > 1) return false
  const parameter = callback.parameters[0]
  if (parameter && (!ctx.ts.isIdentifier(parameter.name) || parameter.initializer !== undefined || parameter.dotDotDotToken !== undefined)) return false
  const event = parameter ? await ctx.program.checker.getSymbolAtLocation(parameter.name as Identifier) : undefined
  if (!ctx.ts.isBlock(callback.body)) return await passiveExpression(ctx, callback.body, event)
  return await everyAsync(
    callback.body.statements,
    async (stmt) =>
      (ctx.ts.isExpressionStatement(stmt) && (await passiveExpression(ctx, stmt.expression, event))) ||
      (ctx.ts.isReturnStatement(stmt) && (stmt.expression === undefined || (await passiveExpression(ctx, stmt.expression, event))))
  )
}

const optionNames = new Set(["capture", "once", "passive", "signal"])

const passiveOptionsEdit = (ctx: FixContext, argument: Expression): TextEdit | undefined => {
  const { ts } = ctx
  const opt = unwrapExpr(ts, argument)
  if (opt.kind === ts.SyntaxKind.TrueKeyword || opt.kind === ts.SyntaxKind.FalseKeyword) return replaceNode(ctx, opt, `{ capture: ${opt.getText(ctx.sf)}, passive: true }`)
  if (!ts.isObjectLiteralExpression(opt)) return undefined
  const names = new Set<string>()
  let passive: Expression | undefined
  for (const prop of opt.properties) {
    if (!ts.isPropertyAssignment(prop) || (!ts.isIdentifier(prop.name) && !ts.isStringLiteral(prop.name))) return undefined
    const name = prop.name.text
    if (!optionNames.has(name) || names.has(name)) return undefined
    names.add(name)
    if (name === "passive") passive = unwrapExpr(ts, prop.initializer)
  }
  if (passive !== undefined) return passive.kind === ts.SyntaxKind.FalseKeyword ? replaceNode(ctx, passive, "true") : undefined
  const at = opt.getStart(ctx.sf) + 1
  const whitespace = /^\s*/.exec(ctx.sf.text.slice(at, opt.end))?.[0] || " "
  const suffix = opt.properties.length > 0 ? "," : ""
  const after = /\s/.test(ctx.sf.text[at] ?? "") ? "" : " "
  return insert(at, `${whitespace}passive: true${suffix}${after}`)
}

export const fixNonPassiveScrollListener = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const call = await uniqueAtSite(ctx, site, (node): node is CallExpression & { readonly expression: PropertyAccessExpression } => listenerCall(ctx, node))
  if (!call || call.questionDotToken || call.expression.questionDotToken || call.arguments.length < 2 || call.arguments.length > 3) return []
  const [eventArg, callback, options] = call.arguments
  if (!eventArg || !ctx.ts.isStringLiteralLike(eventArg) || !callback || !cancelableScroll(eventArg.text, "")) return []
  if ((await hasMemberWrite(ctx, "addEventListener")) || !(await nativeTarget(ctx, call.expression.expression)) || !(await callbackCannotCancel(ctx, callback))) return []
  const edit = options === undefined ? insert(callback.end, ", { passive: true }") : passiveOptionsEdit(ctx, options)
  return edit === undefined ? [] : [edit]
}
