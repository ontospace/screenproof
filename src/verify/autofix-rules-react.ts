// Repair timer ownership and deferred setters in resolved React effects.
import type { ArrowFunction, Block, CallExpression, Expression, FunctionExpression, Identifier, Node, Statement } from "typescript"
import { unwrapExpr } from "./ast-utils"
import { effectCallbackOf, hasOwnReturn, reactStateBinding, type EffectCallback } from "./autofix-react-bindings"
import {
  appendStatement,
  atSite,
  collectNodes,
  freshName,
  globalNameIsAvailable,
  hasMemberWrite,
  insert,
  isBinding,
  isInlineFunction,
  isGlobalIdentifier,
  isSynchronousCallback,
  newlineNear,
  only,
  replaceNode,
  type FindingSite,
  type FixContext,
  type TextEdit,
} from "./autofix-ast"

const allowedTimer = new Map([
  ["setInterval", "clearInterval"],
  ["setTimeout", "clearTimeout"],
  ["requestAnimationFrame", "cancelAnimationFrame"],
])

const nativeTimer = (ctx: FixContext, call: CallExpression, body: Block): string | undefined => {
  if (call.questionDotToken !== undefined) return undefined
  const { ts } = ctx
  const api = call.expression
  if (ts.isIdentifier(api)) {
    const cleanup = allowedTimer.get(api.text)
    return cleanup && isGlobalIdentifier(ctx, api, api.text) && globalNameIsAvailable(ctx, body, cleanup) && !hasMemberWrite(ctx, cleanup) ? cleanup : undefined
  }
  if (!ts.isPropertyAccessExpression(api) || api.questionDotToken || (!isGlobalIdentifier(ctx, api.expression, "window") && !isGlobalIdentifier(ctx, api.expression, "globalThis")))
    return undefined
  const cleanup = allowedTimer.get(api.name.text)
  return cleanup === undefined || hasMemberWrite(ctx, api.name.text) || hasMemberWrite(ctx, cleanup) ? undefined : `${api.expression.getText(ctx.sf)}.${cleanup}`
}

interface Timer {
  readonly call: CallExpression
  readonly handle?: Identifier
}

const timerAtStatement = (ctx: FixContext, stmt: Statement): Timer | undefined => {
  const { ts } = ctx
  if (ts.isExpressionStatement(stmt)) return ts.isCallExpression(stmt.expression) ? { call: stmt.expression } : undefined
  if (!ts.isVariableStatement(stmt) || (stmt.declarationList.flags & ts.NodeFlags.Const) === 0) return undefined
  const decl = only(stmt.declarationList.declarations)
  return decl && ts.isIdentifier(decl.name) && decl.initializer && ts.isCallExpression(decl.initializer) ? { call: decl.initializer, handle: decl.name } : undefined
}

const listenerCapture = (ctx: FixContext, options: Expression | undefined): string | undefined => {
  if (options === undefined) return ""
  const { ts } = ctx
  if (options.kind === ts.SyntaxKind.TrueKeyword) return ", true"
  if (options.kind === ts.SyntaxKind.FalseKeyword) return ""
  if (!ts.isObjectLiteralExpression(options)) return undefined
  const seen = new Set<string>()
  let capture = false
  for (const property of options.properties) {
    if (!ts.isPropertyAssignment(property) || (!ts.isIdentifier(property.name) && !ts.isStringLiteral(property.name))) return undefined
    const name = property.name.text
    if (seen.has(name) || !["capture", "once", "passive"].includes(name)) return undefined
    seen.add(name)
    const kind = property.initializer.kind
    if (kind !== ts.SyntaxKind.TrueKeyword && kind !== ts.SyntaxKind.FalseKeyword) return undefined
    if (name === "capture") capture = kind === ts.SyntaxKind.TrueKeyword
  }
  return capture ? ", true" : ""
}

const freshEffectListener = (ctx: FixContext, handler: Expression, body: Block): boolean => {
  const { ts } = ctx
  if (!ts.isIdentifier(handler)) return false
  const symbol = ctx.program.checker.getSymbolAtLocation(handler)
  const decl = symbol?.valueDeclaration
  return (
    symbol !== undefined &&
    decl !== undefined &&
    ts.isVariableDeclaration(decl) &&
    ts.isVariableDeclarationList(decl.parent) &&
    (decl.parent.flags & ts.NodeFlags.Const) !== 0 &&
    decl.parent.parent.parent === body &&
    decl.end < handler.getStart(ctx.sf) &&
    isInlineFunction(ts, decl.initializer) &&
    collectNodes(ctx, ctx.sf, ts.isIdentifier).every((id) => id === decl.name || id === handler || !isBinding(ctx, id, symbol))
  )
}

const listenerCleanup = (ctx: FixContext, call: CallExpression, body: Block): string | undefined => {
  const { ts } = ctx
  if (call.questionDotToken || call.arguments.length < 2 || call.arguments.length > 3 || hasMemberWrite(ctx, "addEventListener") || hasMemberWrite(ctx, "removeEventListener"))
    return undefined
  const callee = call.expression
  const [type, handler, options] = call.arguments
  if (!type || !ts.isStringLiteralLike(type) || !handler || !freshEffectListener(ctx, handler, body)) return undefined
  const capture = listenerCapture(ctx, options)
  if (capture === undefined) return undefined
  const args = `${type.getText(ctx.sf)}, ${handler.getText(ctx.sf)}${capture}`
  if (isGlobalIdentifier(ctx, callee, "addEventListener") && globalNameIsAvailable(ctx, body, "removeEventListener")) return `removeEventListener(${args});`
  if (!ts.isPropertyAccessExpression(callee) || callee.questionDotToken || callee.name.text !== "addEventListener") return undefined
  if (!isGlobalIdentifier(ctx, callee.expression, "window") && !isGlobalIdentifier(ctx, callee.expression, "document")) return undefined
  return `${callee.expression.getText(ctx.sf)}.removeEventListener(${args});`
}

const effectAtResource = (ctx: FixContext, site: FindingSite): { readonly timer: Timer; readonly effect: EffectCallback } | undefined => {
  const matches: { readonly timer: Timer; readonly effect: EffectCallback; readonly isLast: boolean }[] = []
  for (const block of collectNodes(ctx, ctx.sf, ctx.ts.isBlock)) {
    const effect = effectCallbackOf(ctx, block)
    if (effect === undefined || hasOwnReturn(ctx, effect.body)) continue
    for (const stmt of block.statements) {
      const resource = timerAtStatement(ctx, stmt)
      if (resource !== undefined && atSite(ctx, resource.call, site)) {
        matches.push({ timer: resource, effect, isLast: stmt === block.statements.at(-1) })
      }
    }
  }
  const match = only(matches)
  return match?.isLast ? match : undefined
}

export const fixStrictModeIdempotency = (ctx: FixContext, site: FindingSite): TextEdit[] => {
  const target = effectAtResource(ctx, site)
  if (!target) return []
  const { call, handle } = target.timer
  const { body } = target.effect
  const cleanup = nativeTimer(ctx, call, body)
  if (cleanup === undefined) {
    if (handle !== undefined) return []
    const remove = listenerCleanup(ctx, call, body)
    return remove === undefined ? [] : [appendStatement(ctx, body, `return () => { ${remove} };`)]
  }
  const id = handle?.getText(ctx.sf) ?? freshName(ctx, "timerId")
  const edits = [appendStatement(ctx, body, `return () => { ${cleanup}(${id}); };`)]
  if (handle === undefined) edits.unshift(insert(call.getStart(ctx.sf), `const ${id} = `))
  return edits
}

const nativePromise = (ctx: FixContext, expression: Expression, seen = new Set<Node>()): boolean => {
  const { ts } = ctx
  const value = unwrapExpr(ts, expression)
  if (seen.has(value)) return false
  seen.add(value)
  if (ts.isIdentifier(value)) {
    const declaration = ctx.program.checker.getSymbolAtLocation(value)?.valueDeclaration
    return (
      declaration !== undefined &&
      ts.isVariableDeclaration(declaration) &&
      (declaration.parent.flags & ts.NodeFlags.Const) !== 0 &&
      declaration.initializer !== undefined &&
      nativePromise(ctx, declaration.initializer, seen)
    )
  }
  if (!ts.isCallExpression(value) || value.questionDotToken !== undefined) return false
  return isGlobalIdentifier(ctx, value.expression, "fetch") || nativePromiseMember(ctx, value.expression, seen)
}

const nativePromiseMember = (ctx: FixContext, expression: Expression, seen: Set<Node>): boolean => {
  if (!ctx.ts.isPropertyAccessExpression(expression) || expression.questionDotToken !== undefined) return false
  if (hasMemberWrite(ctx, expression.name.text)) return false
  if (["resolve", "reject", "all", "allSettled", "race", "any"].includes(expression.name.text)) {
    return isGlobalIdentifier(ctx, expression.expression, "Promise")
  }
  return ["then", "catch", "finally"].includes(expression.name.text) && nativePromise(ctx, expression.expression, seen)
}

const harmlessSetterArgument = (ctx: FixContext, callback: ArrowFunction | FunctionExpression, arg: Expression): boolean => {
  const { ts } = ctx
  const value = unwrapExpr(ts, arg)
  if (
    ts.isStringLiteralLike(value) ||
    ts.isNumericLiteral(value) ||
    value.kind === ts.SyntaxKind.TrueKeyword ||
    value.kind === ts.SyntaxKind.FalseKeyword ||
    value.kind === ts.SyntaxKind.NullKeyword
  )
    return true
  if (!ts.isIdentifier(value)) return false
  const declaration = ctx.program.checker.getSymbolAtLocation(value)?.valueDeclaration
  return declaration !== undefined && ts.isParameter(declaration) && declaration.parent === callback
}

const setterCall = (ctx: FixContext, callback: ArrowFunction | FunctionExpression, node: Node): node is CallExpression => {
  const { ts } = ctx
  if (!ts.isCallExpression(node) || node.questionDotToken || !ts.isIdentifier(node.expression) || !reactStateBinding(ctx, node.expression)) return false
  const arg = only(node.arguments)
  return arg !== undefined && harmlessSetterArgument(ctx, callback, arg)
}

const promiseSetterEdit = (ctx: FixContext, callback: Node, then: CallExpression, site: FindingSite, active: string): TextEdit | undefined => {
  const { ts } = ctx
  if (ts.isIdentifier(callback) && atSite(ctx, then, site) && reactStateBinding(ctx, callback)) {
    const item = freshName(ctx, "value")
    return replaceNode(ctx, callback, `(${item}) => { if (${active}) { ${callback.getText(ctx.sf)}(${item}); } }`)
  }
  if (!isInlineFunction(ts, callback) || !isSynchronousCallback(ts, callback)) return undefined
  if (!ts.isBlock(callback.body)) {
    const expression = unwrapExpr(ts, callback.body)
    if (!atSite(ctx, expression, site) || !setterCall(ctx, callback, expression)) return undefined
    return replaceNode(ctx, callback.body, `{ if (${active}) { ${callback.body.getText(ctx.sf)}; } }`)
  }
  const statement = only(
    callback.body.statements.filter((stmt) => ts.isExpressionStatement(stmt) && atSite(ctx, stmt.expression, site) && setterCall(ctx, callback, stmt.expression))
  )
  if (statement === undefined) return undefined
  return replaceNode(ctx, statement, `if (${active}) { ${statement.getText(ctx.sf)} }`)
}

const thenOwner = (ctx: FixContext, node: CallExpression): EffectCallback | undefined => {
  const { ts } = ctx
  if (
    !ts.isPropertyAccessExpression(node.expression) ||
    node.questionDotToken ||
    node.expression.questionDotToken ||
    node.expression.name.text !== "then" ||
    hasMemberWrite(ctx, "then")
  )
    return undefined
  if (!nativePromise(ctx, node.expression.expression)) return undefined
  let current: Node = node
  while (ts.isPropertyAccessExpression(current.parent) || ts.isCallExpression(current.parent)) current = current.parent
  if (!ts.isExpressionStatement(current.parent)) return undefined
  return effectCallbackOf(ctx, current.parent.parent)
}

const declareFlag = (ctx: FixContext, body: Block, flag: string): TextEdit | undefined => {
  const first = body.statements[0]
  if (first === undefined || (ctx.ts.isExpressionStatement(first) && ctx.ts.isStringLiteral(first.expression))) return undefined
  const firstStart = first.getStart(ctx.sf)
  const line = ctx.sf.getLineAndCharacterOfPosition(firstStart).line
  const lineStart = ctx.sf.getLineStarts()[line]!
  const indentation = ctx.sf.text.slice(lineStart, firstStart)
  const position = body.getStart(ctx.sf) + 1
  const before = /^[ \t]*$/.test(indentation) ? `${newlineNear(ctx, position)}${indentation}` : " "
  return insert(position, `${before}let ${flag} = true;${/\s/.test(ctx.sf.text[position] ?? "") ? "" : " "}`)
}

export const fixAsyncUnmountRace = (ctx: FixContext, site: FindingSite): TextEdit[] => {
  const flag = freshName(ctx, "screenproofActive")
  const plans: TextEdit[][] = []
  for (const call of collectNodes(ctx, ctx.sf, ctx.ts.isCallExpression)) {
    const callback = only(call.arguments)
    if (callback === undefined) continue
    const effect = thenOwner(ctx, call)
    if (!effect || hasOwnReturn(ctx, effect.body)) continue
    const guard = promiseSetterEdit(ctx, callback, call, site, flag)
    if (guard === undefined) continue
    const declaration = declareFlag(ctx, effect.body, flag)
    if (declaration !== undefined) {
      plans.push([declaration, guard, appendStatement(ctx, effect.body, `return () => { ${flag} = false; };`)])
    }
  }
  return only(plans) ?? []
}
