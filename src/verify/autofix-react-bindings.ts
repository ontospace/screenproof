// Resolve React hook bindings before changing code that assumes React semantics.
import type { ArrowFunction, Block, CallExpression, FunctionExpression, Identifier, Node, Symbol } from "../lang/ts"
import { isInlineFunction, isReactCall, isSynchronousCallback, type FixContext } from "./autofix-ast"

export interface StateBinding {
  readonly state: Identifier
  readonly setter: Identifier
  readonly stateSymbol: Symbol
  readonly setterSymbol: Symbol
  readonly initializer: CallExpression
}

export const reactStateBinding = async (ctx: FixContext, identifier: Identifier): Promise<StateBinding | undefined> => {
  const { ts } = ctx
  const setterSymbol = await ctx.program.checker.getSymbolAtLocation(identifier)
  const decl = setterSymbol?.valueDeclaration
  if (!setterSymbol || !decl || !ts.isBindingElement(decl) || !ts.isArrayBindingPattern(decl.parent) || decl.parent.elements[1] !== decl) return undefined
  const pattern = decl.parent
  const state = pattern.elements[0]
  const variable = pattern.parent
  if (pattern.elements.length !== 2 || !state || !ts.isBindingElement(state) || !ts.isIdentifier(state.name!) || !ts.isIdentifier(decl.name!)) return undefined
  if (state.initializer || state.dotDotDotToken || decl.initializer || decl.dotDotDotToken || !ts.isVariableDeclaration(variable)) return undefined
  if ((variable.parent.flags & ts.NodeFlags.Const) === 0 || !variable.initializer || !ts.isCallExpression(variable.initializer)) return undefined
  const initializer = variable.initializer
  if (!(await isReactCall(ctx, initializer, "useState"))) return undefined
  const stateSymbol = await ctx.program.checker.getSymbolAtLocation(state.name!)
  return stateSymbol ? { state: state.name!, setter: decl.name!, stateSymbol, setterSymbol, initializer } : undefined
}

export interface EffectCallback {
  readonly fn: ArrowFunction | FunctionExpression
  readonly call: CallExpression
  readonly body: Block
}

export const effectCallbackOf = async (ctx: FixContext, body: Node): Promise<EffectCallback | undefined> => {
  const { ts } = ctx
  if (!ts.isBlock(body)) return undefined
  const fn = body.parent
  if (!isInlineFunction(ts, fn) || fn.body !== body || !isSynchronousCallback(ts, fn) || fn.parameters.length !== 0) return undefined
  const call = fn.parent
  if (!ts.isCallExpression(call) || call.arguments[0] !== fn) return undefined
  return (await isReactCall(ctx, call, "useEffect")) || (await isReactCall(ctx, call, "useLayoutEffect")) ? { fn, call, body } : undefined
}

export const hasOwnReturn = (ctx: FixContext, body: Block, allowed?: Node): boolean => {
  const hasReturn = (node: Node): boolean => {
    if (ctx.ts.isFunctionLike(node)) return false
    if (ctx.ts.isReturnStatement(node) && node !== allowed) return true
    return ctx.ts.forEachChild(node, (child) => (hasReturn(child) ? true : undefined)) === true
  }
  return hasReturn(body)
}
