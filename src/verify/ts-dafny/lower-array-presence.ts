import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { substExprDeep } from "./lower-soundness"
import { irTypeToClass } from "./lower-types"
import { liftReferenceOption } from "./reference-targets"
import { arraySlotType, ownSlot } from "./slot-layout"
import type { IrExpr, IrType } from "./types"

export const presentSlot = (slot: IrExpr): IrExpr => (slot.kind === "index" ? ownSlot(slot.target, slot.index, true) : { kind: "isVariant", target: slot, ctorName: "Some" })
export const slotPayload = (slot: IrExpr): IrExpr => ({ kind: "field", field: "value", target: slot, unwrapOption: true })

export const callbackContext = (ctx: ExprLowerCtx, name: string, type: IrType): ExprLowerCtx => {
  const narrowedOptions = new Set(ctx.narrowedOptions)
  narrowedOptions.delete(name)
  return {
    ...ctx,
    narrowedOptions,
    varTypes: new Map(ctx.varTypes).set(name, irTypeToClass(type)),
    irVarTypes: new Map(ctx.irVarTypes).set(name, type),
  }
}

/** Array methods that use HasProperty never invoke the callback for a hole.
 * Keep a separate branch for each absent result slot. An array whose declared
 * element can itself be undefined needs an independent presence bit. */
export const conditionalArrayCallback = (
  method: string,
  source: IrExpr,
  name: string,
  key: string,
  inBounds: IrExpr,
  body: IrExpr,
  ctx: ExprLowerCtx,
  input: IrType
): IrExpr | undefined => {
  const conditional = !!ctx.typeEnv?.slotValues
  if (conditional && (input.kind !== "option" || !input.holeOnly)) return
  const slot: IrExpr = { kind: "index", target: source, index: { kind: "var", name: key } }
  const replaced = substExprDeep(body, new Map([[name, conditional ? slotPayload(slot) : slot]]))
  // A dense VC has a separate coverage proof. Source replay still needs
  // the actual key set when testing a candidate sparse counterexample.
  const present = conditional ? presentSlot(slot) : ownSlot(source, slot.index, false)
  const range: IrExpr = { kind: "binop", op: "&&", left: inBounds, right: present }
  if (method === "some" || method === "every") {
    const all = method === "every"
    return { kind: "quant", quantifier: all ? "forall" : "exists", vars: [{ name: key }], body: { kind: "binop", op: all ? "==>" : "&&", left: range, right: replaced } }
  }
  if (method !== "map") return
  const result = inferExprType(body, ctx)
  const elemType = conditional ? arraySlotType(result, ctx.typeDecls, ctx.typeEnv?.materializeSlots) : result
  const mapped: IrExpr = conditional
    ? {
        kind: "ternary",
        cond: presentSlot(slot),
        thenExpr: liftReferenceOption(replaced, elemType, ctx),
        elseExpr: { kind: "null", isUndefined: true },
      }
    : replaced
  return { kind: "seqInit", mapSlots: true, len: { kind: "len", target: source }, name: key, guard: inBounds, body: mapped, elemType }
}
