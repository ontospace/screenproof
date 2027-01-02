import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { binary, hasScalarKeyEquality } from "./reference-shapes"
import { referenceReceiver } from "./reference-targets"
import type { IrExpr, IrStmt } from "./types"

export const lowerScalarSetCopy = (source: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const type = resolveTypeAlias(inferExprType(source, ctx), ctx.typeDecls)
  if (type.kind !== "set" || !hasScalarKeyEquality(type.elem, ctx.typeDecls)) return undefined
  ctx.usePrelude("SetCopy")
  return { kind: "call", name: "SetCopy", args: [source], returnType: type }
}

/** Set operations on exact scalar members retain the receiver's identity. */
export const lowerScalarSetEdit = async (
  expression: import("../../lang/ts").CallExpression,
  ctx: ExprLowerCtx,
  lower: (expression: import("../../lang/ts").Expression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrStmt | undefined> => {
  const { ts } = ctx
  const access = expression.expression
  if (!ts.isPropertyAccessExpression(access) || access.questionDotToken || expression.questionDotToken || expression.arguments.some(ts.isSpreadElement)) return undefined
  const method = access.name.text
  const count = expression.arguments.length
  if (!(((method === "add" || method === "delete") && count === 1) || (method === "clear" && count === 0))) return undefined
  const receiver = await referenceReceiver(access.expression, ts, ctx)
  if (!receiver || receiver.type.kind !== "set" || !hasScalarKeyEquality(receiver.type.elem, ctx.typeDecls)) return undefined
  const { base, name, type } = receiver
  ctx.referenceMutationSites?.add(expression.getStart())
  const value: IrExpr =
    method === "clear"
      ? { kind: "set", elems: [] }
      : binary(method === "add" ? "+" : "-", base, { kind: "set", elems: [await lower(expression.arguments[0]!, { ...ctx, expectedType: type.elem })] })
  return { kind: "assign", target: name, value, mutatesReference: "set-edit", referenceTarget: base }
}
