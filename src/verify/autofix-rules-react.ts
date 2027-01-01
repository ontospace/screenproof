// Repair timer ownership and deferred setters in resolved React effects.
import { everyAsync, filterAsync } from "../lang/ts/async"
import type { ArrowFunction, Block, CallExpression, Expression, FunctionExpression, Identifier, Node, Statement } from "../lang/ts"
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

const nativeTimer = async (ctx: FixContext, call: CallExpression, body: Block): Promise<string | undefined> => {
  if (call.questionDotToken !== undefined) return undefined
  const { ts } = ctx
  const api = call.expression
  if (ts.isIdentifier(api)) {
    const cleanup = allowedTimer.get(api.text)
    return cleanup && (await isGlobalIdentifier(ctx, api, api.text)) && (await globalNameIsAvailable(ctx, body, cleanup)) && !(await hasMemberWrite(ctx, cleanup))
      ? cleanup
      : undefined
  }
  if (
    !ts.isPropertyAccessExpression(api) ||
    api.questionDotToken ||
    (!(await isGlobalIdentifier(ctx, api.expression, "window")) && !(await isGlobalIdentifier(ctx, api.expression, "globalThis")))
  )
    return undefined
  const cleanup = allowedTimer.get(api.name.text)
  return cleanup === undefined || (await hasMemberWrite(ctx, api.name.text)) || (await hasMemberWrite(ctx, cleanup)) ? undefined : `${api.expression.getText(ctx.sf)}.${cleanup}`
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

const freshEffectListener = async (ctx: FixContext, handler: Expression, body: Block): Promise<boolean> => {
  const { ts } = ctx
  if (!ts.isIdentifier(handler)) return false
  const symbol = await ctx.program.checker.getSymbolAtLocation(handler)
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
    (await everyAsync(await collectNodes(ctx, ctx.sf, ts.isIdentifier), async (id) => id === decl.name || id === handler || !(await isBinding(ctx, id, symbol))))
  )
}

const listenerCleanup = async (ctx: FixContext, call: CallExpression, body: Block): Promise<string | undefined> => {
  const { ts } = ctx
  if (
    call.questionDotToken ||
    call.arguments.length < 2 ||
    call.arguments.length > 3 ||
    (await hasMemberWrite(ctx, "addEventListener")) ||
    (await hasMemberWrite(ctx, "removeEventListener"))
  )
    return undefined
  const callee = call.expression
  const [type, handler, options] = call.arguments
  if (!type || !ts.isStringLiteralLike(type) || !handler || !(await freshEffectListener(ctx, handler, body))) return undefined
  const capture = listenerCapture(ctx, options)
  if (capture === undefined) return undefined
  const args = `${type.getText(ctx.sf)}, ${handler.getText(ctx.sf)}${capture}`
  if ((await isGlobalIdentifier(ctx, callee, "addEventListener")) && (await globalNameIsAvailable(ctx, body, "removeEventListener"))) return `removeEventListener(${args});`
  if (!ts.isPropertyAccessExpression(callee) || callee.questionDotToken || callee.name.text !== "addEventListener") return undefined
  if (!(await isGlobalIdentifier(ctx, callee.expression, "window")) && !(await isGlobalIdentifier(ctx, callee.expression, "document"))) return undefined
  return `${callee.expression.getText(ctx.sf)}.removeEventListener(${args});`
}

const effectAtResource = async (ctx: FixContext, site: FindingSite): Promise<{ readonly timer: Timer; readonly effect: EffectCallback } | undefined> => {
  const matches: { readonly timer: Timer; readonly effect: EffectCallback; readonly isLast: boolean }[] = []
  for (const block of await collectNodes(ctx, ctx.sf, ctx.ts.isBlock)) {
    const effect = await effectCallbackOf(ctx, block)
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

export const fixStrictModeIdempotency = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const target = await effectAtResource(ctx, site)
  if (!target) return []
  const { call, handle } = target.timer
  const { body } = target.effect
  const cleanup = await nativeTimer(ctx, call, body)
  if (cleanup === undefined) {
    if (handle !== undefined) return []
    const remove = await listenerCleanup(ctx, call, body)
    return remove === undefined ? [] : [appendStatement(ctx, body, `return () => { ${remove} };`)]
  }
  const id = handle?.getText(ctx.sf) ?? (await freshName(ctx, "timerId"))
  const edits = [appendStatement(ctx, body, `return () => { ${cleanup}(${id}); };`)]
  if (handle === undefined) edits.unshift(insert(call.getStart(ctx.sf), `const ${id} = `))
  return edits
}

const nativePromise = async (ctx: FixContext, expression: Expression, seen = new Set<Node>()): Promise<boolean> => {
  const { ts } = ctx
  const value = unwrapExpr(ts, expression)
  if (seen.has(value)) return false
  seen.add(value)
  if (ts.isIdentifier(value)) {
    const declaration = (await ctx.program.checker.getSymbolAtLocation(value))?.valueDeclaration
    return (
      declaration !== undefined &&
      ts.isVariableDeclaration(declaration) &&
      (declaration.parent.flags & ts.NodeFlags.Const) !== 0 &&
      declaration.initializer !== undefined &&
      (await nativePromise(ctx, declaration.initializer, seen))
    )
  }
  if (!ts.isCallExpression(value) || value.questionDotToken !== undefined) return false
  return (await isGlobalIdentifier(ctx, value.expression, "fetch")) || (await nativePromiseMember(ctx, value.expression, seen))
}

const nativePromiseMember = async (ctx: FixContext, expression: Expression, seen: Set<Node>): Promise<boolean> => {
  if (!ctx.ts.isPropertyAccessExpression(expression) || expression.questionDotToken !== undefined) return false
  if (await hasMemberWrite(ctx, expression.name.text)) return false
  if (["resolve", "reject", "all", "allSettled", "race", "any"].includes(expression.name.text)) {
    return await isGlobalIdentifier(ctx, expression.expression, "Promise")
  }
  return ["then", "catch", "finally"].includes(expression.name.text) && (await nativePromise(ctx, expression.expression, seen))
}

const harmlessSetterArgument = async (ctx: FixContext, callback: ArrowFunction | FunctionExpression, arg: Expression): Promise<boolean> => {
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
  const declaration = (await ctx.program.checker.getSymbolAtLocation(value))?.valueDeclaration
  return declaration !== undefined && ts.isParameter(declaration) && declaration.parent === callback
}

const setterCall = async (ctx: FixContext, callback: ArrowFunction | FunctionExpression, node: Node): Promise<boolean> => {
  const { ts } = ctx
  if (!ts.isCallExpression(node) || node.questionDotToken || !ts.isIdentifier(node.expression) || !(await reactStateBinding(ctx, node.expression))) return false
  const arg = only(node.arguments)
  return arg !== undefined && (await harmlessSetterArgument(ctx, callback, arg))
}

const promiseSetterEdit = async (ctx: FixContext, callback: Node, then: CallExpression, site: FindingSite, active: string): Promise<TextEdit | undefined> => {
  const { ts } = ctx
  if (ts.isIdentifier(callback) && atSite(ctx, then, site) && (await reactStateBinding(ctx, callback))) {
    const item = await freshName(ctx, "value")
    return replaceNode(ctx, callback, `(${item}) => { if (${active}) { ${callback.getText(ctx.sf)}(${item}); } }`)
  }
  if (!isInlineFunction(ts, callback) || !isSynchronousCallback(ts, callback)) return undefined
  if (!ts.isBlock(callback.body)) {
    const expression = unwrapExpr(ts, callback.body)
    if (!atSite(ctx, expression, site) || !(await setterCall(ctx, callback, expression))) return undefined
    return replaceNode(ctx, callback.body, `{ if (${active}) { ${callback.body.getText(ctx.sf)}; } }`)
  }
  const statement = only(
    await filterAsync(
      callback.body.statements,
      async (stmt) => ts.isExpressionStatement(stmt) && atSite(ctx, stmt.expression, site) && (await setterCall(ctx, callback, stmt.expression))
    )
  )
  if (statement === undefined) return undefined
  return replaceNode(ctx, statement, `if (${active}) { ${statement.getText(ctx.sf)} }`)
}

const thenOwner = async (ctx: FixContext, node: CallExpression): Promise<EffectCallback | undefined> => {
  const { ts } = ctx
  if (
    !ts.isPropertyAccessExpression(node.expression) ||
    node.questionDotToken ||
    node.expression.questionDotToken ||
    node.expression.name.text !== "then" ||
    (await hasMemberWrite(ctx, "then"))
  )
    return undefined
  if (!(await nativePromise(ctx, node.expression.expression))) return undefined
  let current: Node = node
  while (ts.isPropertyAccessExpression(current.parent) || ts.isCallExpression(current.parent)) current = current.parent
  if (!ts.isExpressionStatement(current.parent)) return undefined
  return await effectCallbackOf(ctx, current.parent.parent)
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

export const fixAsyncUnmountRace = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const flag = await freshName(ctx, "screenproofActive")
  const plans: TextEdit[][] = []
  for (const call of await collectNodes(ctx, ctx.sf, ctx.ts.isCallExpression)) {
    const callback = only(call.arguments)
    if (callback === undefined) continue
    const effect = await thenOwner(ctx, call)
    if (!effect || hasOwnReturn(ctx, effect.body)) continue
    const guard = await promiseSetterEdit(ctx, callback, call, site, flag)
    if (guard === undefined) continue
    const declaration = declareFlag(ctx, effect.body, flag)
    if (declaration !== undefined) {
      plans.push([declaration, guard, appendStatement(ctx, effect.body, `return () => { ${flag} = false; };`)])
    }
  }
  return only(plans) ?? []
}
