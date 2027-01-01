import type { ExprLowerCtx } from "./lower-expr"
import { allowUndefined, resolveTypeAlias } from "./lower-type-aliases"
import type { IrExpr, IrType, IrTypeDecl } from "./types"

type Option = Extract<IrType, { kind: "option" }>

/** A sparse primitive array needs a presence bit independent of its value
 * if the element type admits undefined. The outer None is a hole. An own
 * undefined property is Some(None), and an own null is Some(Null). */
export const arraySlotType = (elem: IrType, decls?: ReadonlyMap<string, IrTypeDecl>, materialize = false): IrType => {
  const value = resolveTypeAlias(elem, decls)
  if (value.kind === "option") {
    const inner = resolveTypeAlias(value.inner, decls)
    if (materialize || inner.kind === "prim" || inner.kind === "literal") {
      if (materialize && value.absence === "null") return { kind: "option", inner: allowUndefined(value, decls), holeOnly: true, inputDefined: true }
      return { kind: "option", inner: value, holeOnly: true }
    }
    // Reference-valued arrays also carry an identity shadow. Do not
    // equate None with a hole when that shadow lacks the presence bit.
    return allowUndefined(value, decls)
  }
  if (materialize) return { kind: "option", inner: allowUndefined(elem, decls), holeOnly: true, inputDefined: true }
  return { kind: "option", inner: elem, holeOnly: true }
}

export const hasSlotPayload = (elem: IrType): elem is Option & { inner: Option } => elem.kind === "option" && !!elem.holeOnly && elem.inner.kind === "option"

/** Get reads a hole as undefined. Operations that first check HasProperty
 * (e.g. indexOf) consume the outer slot instead. */
export const readSlot = (slot: IrExpr, elem: IrType, ctx: ExprLowerCtx): IrExpr => {
  if (!hasSlotPayload(elem)) return slot
  ctx.usePrelude("SpReadSlot")
  return { kind: "call", name: "SpReadSlot", args: [slot], returnType: allowUndefined(elem.inner, ctx.typeDecls) }
}

export const readSlots = (target: IrExpr, elem: IrType, ctx: ExprLowerCtx): IrExpr => {
  if (!hasSlotPayload(elem)) return target
  ctx.usePrelude("SpReadSlots")
  return { kind: "call", name: "SpReadSlots", args: [target], returnType: { kind: "seq", elem: allowUndefined(elem.inner, ctx.typeDecls) } }
}

export const ownSlot = (target: IrExpr, index: IrExpr, checkPresence: boolean): IrExpr => ({
  kind: "call",
  name: checkPresence ? "SpPresentSlot" : "SpOwnSlot",
  args: [target, index],
  ownSlotTest: true,
  returnType: { kind: "prim", name: "bool" },
})
