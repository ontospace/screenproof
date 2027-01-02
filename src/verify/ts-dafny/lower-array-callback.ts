import type { TsExpression } from "../ast-utils"
import { childrenOf } from "./ir-children"
import { callbackContext, conditionalArrayCallback } from "./lower-array-presence"
import type { ExprLowerCtx } from "./lower-expr"
import { isSafeFilterBody } from "./lower-expr-helpers"
import { inferExprType } from "./lower-expr-types"
import { PRIM_INT, resolveTypeAlias } from "./lower-types"
import { evaluateSourceOnce } from "./source-evaluation"
import type { IrExpr, IrType } from "./types"

type Lower = (e: TsExpression, ctx: ExprLowerCtx) => Promise<IrExpr>

export const indexedOrBlock = (cb: TsExpression | undefined, { ts }: ExprLowerCtx): boolean =>
  !!cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) && (cb.parameters.length !== 1 || ts.isBlock(cb.body) || !!cb.asteriskToken || !!cb.modifiers?.length)

// An immutable callback can be translated as a sequence initializer. Keep
// ordered lets for its local bindings, including unused initializer checks.
const pure = (expr: IrExpr): boolean => {
  if (expr.kind === "let" || expr.kind === "record" || expr.kind === "ternary" || expr.kind === "recordUpdate") return childrenOf(expr).every(pure)
  return isSafeFilterBody(expr)
}

const callbackBody = async (node: import("../../lang/ts").ConciseBody, ctx: ExprLowerCtx, lower: Lower): Promise<IrExpr | undefined> => {
  const { ts, freshTemp } = ctx
  if (!ts.isBlock(node)) return await lower(node, ctx)
  const last = node.statements.at(-1)
  if (!freshTemp || !last || !ts.isReturnStatement(last) || !last.expression) return
  const lexicals = new Map(ctx.localNameMap)
  const bindings: { name: string; initializer: TsExpression }[] = []
  const declared = new Set<string>()
  for (const statement of node.statements.slice(0, -1)) {
    if (!ts.isVariableStatement(statement) || !(statement.declarationList.flags & ts.NodeFlags.Const)) return
    for (const item of statement.declarationList.declarations) {
      if (!item.initializer || !ts.isIdentifier(item.name) || declared.has(item.name.text)) return
      const name = freshTemp("spCallback")
      declared.add(item.name.text)
      lexicals.set(item.name.text, name)
      bindings.push({ name, initializer: item.initializer })
    }
  }
  let scope: ExprLowerCtx = { ...ctx, localNameMap: lexicals }
  const unbound = new Set(bindings.map((b) => b.name))
  const deferred = (e: IrExpr): boolean => (e.kind === "var" && unbound.has(e.name)) || childrenOf(e).some(deferred)
  const values: { name: string; value: IrExpr; bindingType: IrType }[] = []
  for (const { name, initializer } of bindings) {
    const value = await lower(initializer, { ...scope, expectedType: undefined })
    const bindingType = inferExprType(value, scope)
    if (bindingType.kind === "unknown" || deferred(value)) return
    unbound.delete(name)
    values.push({ name, value, bindingType })
    scope = callbackContext(scope, name, bindingType)
  }
  return values.reduceRight<IrExpr>((body, binding) => ({ kind: "let", ...binding, body }), await lower(last.expression, scope))
}

/** Supply map's element and numeric index at the same occupied source slot.
 * Each mapped result has independent storage. The ordinary callback lowering
 * guards the entire body by slot presence, including its local declarations. */
export const lowerMappedCallback = async (node: import("../../lang/ts").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lower: Lower): Promise<IrExpr | undefined> => {
  const { ts, freshTemp } = ctx
  const cb = node.arguments[0]
  if (!freshTemp || node.arguments.length !== 1 || !cb || (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb))) return
  if (cb.asteriskToken || cb.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) || cb.name || cb.parameters.length > 2) return
  const owner = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
  if (owner.kind !== "seq") return
  const element = freshTemp("spElement")
  const key = freshTemp("spK")
  const lexical = new Map(ctx.localNameMap)
  for (const [i, p] of cb.parameters.entries()) {
    if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) return
    lexical.set(p.name.text, i === 0 ? element : key)
  }
  const input = owner.elem
  const expected = ctx.expectedType && resolveTypeAlias(ctx.expectedType, ctx.typeDecls)
  const output = expected?.kind === "seq" ? expected.elem : undefined
  const child = callbackContext({ ...ctx, localNameMap: lexical, expectedType: output }, element, input.kind === "option" && input.holeOnly ? input.inner : input)
  const scope = callbackContext(child, key, PRIM_INT)
  const body = await callbackBody(cb.body, scope, lower)
  if (!body || !pure(body)) return
  const index: IrExpr = { kind: "var", name: key }
  let supported = true
  const result = await evaluateSourceOnce(
    target,
    ctx,
    "spMapSource",
    async (source) => {
      const guard: IrExpr = {
        kind: "binop",
        op: "&&",
        left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: index },
        right: { kind: "binop", op: "<", left: index, right: { kind: "len", target: source } },
      }
      const mapped = conditionalArrayCallback("map", source, element, key, guard, body, scope, input)
      if (!mapped) supported = false
      return mapped ?? source
    },
    owner
  )
  return supported ? result : undefined
}
