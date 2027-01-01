import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { allowUndefined, resolveTypeAlias } from "./lower-type-aliases"
import { PRIM_INT } from "./lower-types"
import { lowerUtf16Iterator } from "./lower-utf16"
import { lowerSingleSpread } from "./reference-spreads"
import { liftReferenceOption } from "./reference-targets"
import type { IrArrayEdit, IrExpr } from "./types"

const operation = (name: string): IrArrayEdit["operation"] | undefined => {
  switch (name) {
    case "push":
    case "unshift":
    case "pop":
    case "shift":
    case "reverse":
      return name
    default:
      return undefined
  }
}

/** Preserve the result of a dense array edit when it occurs in an expression. */
export const lowerReferenceArrayEdit = (
  node: import("typescript").CallExpression,
  ctx: ExprLowerCtx,
  lower: (e: import("typescript").Expression, ctx: ExprLowerCtx) => IrExpr
): IrExpr | undefined => {
  const { ts } = ctx
  const access = node.expression
  if (!ts.isPropertyAccessExpression(access) || access.questionDotToken || node.questionDotToken) return undefined
  const method = operation(access.name.text)
  if (!method) return undefined
  const receiver = lower(access.expression, ctx)
  const type = resolveTypeAlias(inferExprType(receiver, ctx), ctx.typeDecls)
  if (type.kind !== "seq") return undefined
  if (method === "pop" || method === "shift") ctx.readArraySlot?.(type.elem)
  const spread: number[] = []
  const args = node.arguments.map((arg, i) => {
    if (ts.isSpreadElement(arg)) {
      spread.push(i)
      const value = lower(arg.expression, ctx)
      return lowerSingleSpread(lowerUtf16Iterator(value, ctx) ?? value, ctx)
    }
    const value = lower(arg, { ...ctx, expectedType: method === "push" || method === "unshift" ? type.elem : undefined })
    return method === "push" || method === "unshift" ? liftReferenceOption(value, type.elem, ctx) : value
  })
  const returnType = method === "reverse" ? type : method === "pop" || method === "shift" ? allowUndefined(type.elem, ctx.typeDecls) : PRIM_INT
  ctx.referenceMutationSites?.add(node.getStart())
  return { kind: "call", name: "spArrayEdit", args: [receiver, ...args], arrayEdit: { operation: method, spread }, returnType }
}
