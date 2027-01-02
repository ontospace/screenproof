// Fix a provably stable list identity or return a known disposer to React.
import { everyAsync } from "../lang/ts/async"
import type { ArrayLiteralExpression, CallExpression, Expression, Identifier, Node, Statement } from "../lang/ts"
import { unwrapExpr } from "./ast-utils"
import { effectCallbackOf, hasOwnReturn } from "./autofix-react-bindings"
import { isJsxOpen, jsxAttrs, type JsxOpen } from "./autofix-rules-dom"
import {
  appendStatement,
  collectNodes,
  insert,
  isBinding,
  isInlineFunction,
  isSynchronousCallback,
  only,
  replaceNode,
  uniqueAtSite,
  type FindingSite,
  type FixContext,
  type TextEdit,
} from "./autofix-ast"

const jsxMapCallback = (ctx: FixContext, jsx: JsxOpen): import("../lang/ts").ArrowFunction | undefined => {
  const { ts } = ctx
  let element: Node = ts.isJsxOpeningElement(jsx) ? jsx.parent : jsx
  while (ts.isParenthesizedExpression(element.parent)) element = element.parent
  const callback = element.parent
  return ts.isArrowFunction(callback) && callback.body === element && isSynchronousCallback(ts, callback) ? callback : undefined
}

const literalMap = (ctx: FixContext, callback: import("../lang/ts").ArrowFunction): ArrayLiteralExpression | undefined => {
  const { ts } = ctx
  const call = callback.parent
  if (!ts.isCallExpression(call) || call.questionDotToken || call.arguments[0] !== callback) return undefined
  const callee = call.expression
  if (!ts.isPropertyAccessExpression(callee) || callee.questionDotToken || callee.name.text !== "map") return undefined
  const input = unwrapExpr(ts, callee.expression)
  return ts.isArrayLiteralExpression(input) ? input : undefined
}

const keyOfLiteral = (ctx: FixContext, expr: Expression): string | undefined => {
  const value = unwrapExpr(ctx.ts, expr)
  if (ctx.ts.isStringLiteralLike(value)) return value.text
  if (ctx.ts.isNumericLiteral(value) && Number.isFinite(Number(value.text))) return String(Number(value.text))
  return undefined
}

const recordId = (ctx: FixContext, expr: Expression): string | undefined => {
  const { ts } = ctx
  const value = unwrapExpr(ts, expr)
  if (!ts.isObjectLiteralExpression(value)) return undefined
  const byName = new Map<string, Expression>()
  for (const property of value.properties) {
    if (!ts.isPropertyAssignment(property) || (!ts.isIdentifier(property.name) && !ts.isStringLiteral(property.name))) return undefined
    const name = property.name.text
    if (name === "__proto__" || byName.has(name)) return undefined
    byName.set(name, property.initializer)
  }
  const id = byName.get("id")
  return id === undefined ? undefined : keyOfLiteral(ctx, id)
}

const uniqueKeys = (values: readonly (string | undefined)[]): boolean =>
  values.length >= 2 && values.every((value) => value !== undefined) && new Set(values).size === values.length

const itemKey = (ctx: FixContext, items: ArrayLiteralExpression, item: Identifier): string | undefined => {
  const name = item.getText(ctx.sf)
  if (uniqueKeys(items.elements.map((expr) => keyOfLiteral(ctx, expr)))) return name
  if (uniqueKeys(items.elements.map((expr) => recordId(ctx, expr)))) return `${name}.id`
  return undefined
}

/** Use key strings that are unique within a fresh literal array on every render. */
export const fixListKey = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const open = await uniqueAtSite(ctx, site, (node): node is JsxOpen => isJsxOpen(ctx, node) && jsxMapCallback(ctx, node) !== undefined)
  if (!open) return []
  const attrs = jsxAttrs(ctx, open)
  const callback = jsxMapCallback(ctx, open)
  if (!attrs || !callback) return []
  const first = callback.parameters[0]
  if (!first || !ctx.ts.isIdentifier(first.name) || first.dotDotDotToken || first.initializer) return []
  const items = literalMap(ctx, callback)
  const key = items && itemKey(ctx, items, first.name)
  if (key === undefined) return []
  const old = attrs.get("key")
  if (old === undefined) return [insert(open.tagName.end, ` key={${key}}`)]
  const second = callback.parameters[1]
  const current = old.initializer
  if (!second || !ctx.ts.isIdentifier(second.name) || !current || !ctx.ts.isJsxExpression(current) || !current.expression) return []
  const expression = unwrapExpr(ctx.ts, current.expression)
  const index = await ctx.program.checker.getSymbolAtLocation(second.name)
  if (!index || !ctx.ts.isIdentifier(expression) || !(await isBinding(ctx, expression, index))) return []
  // Read the key before any other JSX attribute can mutate the current item.
  return open.attributes.properties[0] === old ? [replaceNode(ctx, expression, key)] : []
}

const literalDisposer = async (ctx: FixContext, call: CallExpression): Promise<boolean> => {
  const { ts } = ctx
  if (!ts.isIdentifier(call.expression) || call.questionDotToken) return false
  const symbol = await ctx.program.checker.getSymbolAtLocation(call.expression)
  const declaration = symbol?.valueDeclaration
  if (!symbol || !declaration || !ts.isFunctionDeclaration(declaration) || !declaration.body || declaration.asteriskToken || !ts.isSourceFile(declaration.parent)) return false
  const stable = await everyAsync(
    await collectNodes(ctx, ctx.sf, ts.isIdentifier),
    async (id) => id === declaration.name || !(await isBinding(ctx, id, symbol)) || (ts.isCallExpression(id.parent) && id.parent.expression === id)
  )
  if (!stable) return false
  if (!ts.getJSDocTags(declaration).some((tag) => tag.tagName.text === "screenproof-cleanup")) return false
  if (declaration.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.AsyncKeyword)) return false
  const last = declaration.body.statements.at(-1)
  if (!last || !ts.isReturnStatement(last) || !last.expression || hasOwnReturn(ctx, declaration.body, last)) return false
  const dispose = unwrapExpr(ts, last.expression)
  if (!isInlineFunction(ts, dispose) || !isSynchronousCallback(ts, dispose) || dispose.parameters.length !== 0) return false
  const signature = await ctx.program.checker.getSignatureFromDeclaration(dispose)
  if (!signature) return false
  return ((await ctx.program.checker.getReturnTypeOfSignature(signature)).flags & (ts.TypeFlags.Void | ts.TypeFlags.Undefined | ts.TypeFlags.Never)) !== 0
}

interface DisposerSite {
  readonly statement: Statement
  readonly handle?: Identifier
}

const disposerAt = async (ctx: FixContext, call: CallExpression): Promise<DisposerSite | undefined> => {
  const { ts } = ctx
  const owner = call.parent
  if (ts.isExpressionStatement(owner) && owner.expression === call) return { statement: owner }
  if (!ts.isVariableDeclaration(owner) || owner.initializer !== call || !ts.isIdentifier(owner.name)) return undefined
  const declarations = owner.parent
  if (!ts.isVariableDeclarationList(declarations) || (declarations.flags & ts.NodeFlags.Const) === 0 || only(declarations.declarations) !== owner) return undefined
  if (!ts.isVariableStatement(declarations.parent)) return undefined
  const symbol = await ctx.program.checker.getSymbolAtLocation(owner.name)
  if (!symbol || !(await everyAsync(await collectNodes(ctx, ctx.sf, ts.isIdentifier), async (id) => id === owner.name || !(await isBinding(ctx, id, symbol))))) return undefined
  return { statement: declarations.parent, handle: owner.name }
}

/** Register an otherwise unused disposer in the effect's cleanup. */
export const fixJsdocCleanup = async (ctx: FixContext, site: FindingSite): Promise<TextEdit[]> => {
  const { ts } = ctx
  const call = await uniqueAtSite(
    ctx,
    site,
    (node): node is CallExpression =>
      ts.isCallExpression(node) &&
      ((ts.isExpressionStatement(node.parent) && node.parent.expression === node) || (ts.isVariableDeclaration(node.parent) && node.parent.initializer === node))
  )
  if (!call || !(await literalDisposer(ctx, call))) return []
  const target = await disposerAt(ctx, call)
  if (!target) return []
  const effect = await effectCallbackOf(ctx, target.statement.parent)
  if (!effect || hasOwnReturn(ctx, effect.body) || effect.body.statements.at(-1) !== target.statement) return []
  const callee = effect.call.expression
  if (!ts.isIdentifier(callee) || !["useEffect", "useLayoutEffect"].includes(callee.text)) return []
  return target.handle === undefined ? [insert(call.getStart(ctx.sf), "return ")] : [appendStatement(ctx, effect.body, `return () => { ${target.handle.getText(ctx.sf)}(); };`)]
}
