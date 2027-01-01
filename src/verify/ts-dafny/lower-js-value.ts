import { payloadModel, type JS_VALUE_PRELUDE } from "./js-value-model"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { observeOption } from "./source-evaluation"
import type { IrExpr, IrType } from "./types"

const call = (ctx: ExprLowerCtx, name: keyof typeof JS_VALUE_PRELUDE, ...args: IrExpr[]): IrExpr => {
  ctx.usePrelude(name)
  return { kind: "call", name, args, returnType: { kind: "prim", name: "bool" } }
}

export const payloadTruth = (value: IrExpr, type: IrType, ctx: ExprLowerCtx): IrExpr | undefined => {
  const model = payloadModel(type, ctx.typeDecls)
  if (!model) return undefined
  const target = observeOption(value, type, ctx)
  if (model === "SpJsObject") return { kind: "isVariant", target, ctorName: "Some" }
  return call(ctx, model === "SpTextOrObject" ? "SpTextIsTruthy" : "SpJsIsTruthy", target)
}

export const payloadEquality = (a: IrExpr, b: IrExpr, sameValue: boolean, ctx: ExprLowerCtx): IrExpr | undefined => {
  const left = resolveTypeAlias(inferExprType(a, ctx), ctx.typeDecls)
  const right = resolveTypeAlias(inferExprType(b, ctx), ctx.typeDecls)
  const l = payloadModel(left, ctx.typeDecls)
  const r = payloadModel(right, ctx.typeDecls)
  if (!l && !r) return undefined
  if (l && l === r) {
    const x = observeOption(a, left, ctx)
    const y = observeOption(b, right, ctx)
    return l === "SpJsPayload" ? call(ctx, sameValue ? "SpJsSameValue" : "SpJsStrictEqual", x, y) : { kind: "binop", op: "==", left: x, right: y, strict: true }
  }
  if (l === "SpTextOrObject" && right.kind === "prim" && right.name === "string") return call(ctx, "SpTextEqualsString", observeOption(a, left, ctx), b)
  // Reversing a literal and an operand preserves evaluation order.
  if (r === "SpTextOrObject" && a.kind === "string") return call(ctx, "SpTextEqualsString", observeOption(b, right, ctx), a)
  // A key cannot safely be compared with a different representation.
  return { kind: "raw", code: "/* mixed dynamic equality */ __Unlowerable__" }
}
