import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { PRIM_STRING } from "./lower-types"
import { requiredReceiver } from "./projection"
import { arraySlotType } from "./slot-layout"
import type { IrExpr, IrType } from "./types"

export const keySequence = { kind: "seq", elem: PRIM_STRING } as const

/** Keys creates a fresh, dense array. Preserve the array slot representation
 * selected for the rest of this compilation, including nested options. */
export const denseKeys = (expr: IrExpr, ctx: ExprLowerCtx): IrExpr => {
  if (!ctx.typeEnv?.slotValues) return expr
  const elem = arraySlotType(PRIM_STRING, ctx.typeDecls, ctx.typeEnv.materializeSlots)
  const wrap = (value: IrExpr, element: IrType): IrExpr => ({ kind: "call", name: "SpWrapSlots", args: [value], returnType: { kind: "seq", elem: element } })
  return wrap(elem.kind === "option" && elem.inner.kind === "option" ? wrap(expr, elem.inner) : expr, elem)
}

export const lowerRecordOperation = (member: string | undefined, argument: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const target = requiredReceiver(argument, ctx)
  const type = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
  if (type.kind !== "map") return
  const key = resolveTypeAlias(type.key, ctx.typeDecls)
  if (key.kind !== "prim" || key.name !== "string") return
  if (member === "keys" && type.objectProperties) {
    return denseKeys({ kind: "call", name: "SpObjectKeys", args: [target], returnType: keySequence }, ctx)
  }
  if (member === "fromEntries" && !type.objectProperties) {
    return { kind: "call", name: "SpFromEntries", args: [target], returnType: { ...type, objectProperties: true } }
  }
  return
}
