import type { ExprLowerCtx } from "./lower-expr"
import { binary, hasScalarKeyEquality } from "./reference-shapes"
import { liftReferenceOption, referenceReceiver } from "./reference-targets"
import type { IrExpr, IrStmt } from "./types"

/** Lower statement-form edits on a native Map whose keys have the same
 * equality in JavaScript and Dafny. Receivers can be nested data fields. */
export const lowerReferenceMapEdit = async (
  expression: import("../../lang/ts").CallExpression,
  ctx: ExprLowerCtx,
  lower: (expression: import("../../lang/ts").Expression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrStmt | undefined> => {
  const { ts } = ctx
  const access = expression.expression
  if (!ts.isPropertyAccessExpression(access) || access.questionDotToken || expression.questionDotToken || expression.arguments.some(ts.isSpreadElement)) return undefined
  const method = access.name.text
  const count = expression.arguments.length
  if (!((method === "set" && count === 2) || (method === "delete" && count === 1) || (method === "clear" && count === 0))) return undefined
  const receiver = await referenceReceiver(access.expression, ts, ctx)
  if (!receiver || receiver.type.kind !== "map" || receiver.type.objectProperties || !hasScalarKeyEquality(receiver.type.key, ctx.typeDecls)) return undefined
  const { base, name, type } = receiver
  ctx.referenceMutationSites?.add(expression.getStart())
  if (method === "clear") {
    return { kind: "assign", target: name, value: { kind: "map", entries: [] }, mutatesReference: "map-edit", referenceTarget: base }
  }
  const key = await lower(expression.arguments[0]!, { ...ctx, expectedType: type.key })
  if (method === "delete") {
    return { kind: "assign", target: name, value: binary("-", base, { kind: "set", elems: [key] }), mutatesReference: "map-edit", referenceTarget: base }
  }
  const value = liftReferenceOption(await lower(expression.arguments[1]!, { ...ctx, expectedType: type.value }), type.value, ctx)
  return { kind: "assign", target: name, index: key, value, mutatesReference: "map-write", referenceTarget: base }
}
