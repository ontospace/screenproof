import { call, choose, inBounds, index, intType, length, tagOf, variable, variant, type ReferenceShape } from "./reference-shapes"
import { hasSlotPayload } from "./slot-layout"
import type { IrExpr, IrType } from "./types"

/** Get and a subsequent wrap can change key membership. They never
 * change the object stored in a slot, or a null/undefined identity. */
export const slotSource = (expr: IrExpr): IrExpr => (expr.kind === "call" && expr.name === "SpReadSlots" && expr.args[0] ? expr.args[0] : expr)

/** includes compares the token at every index. indexOf first checks
 * membership, so keep the key bit independent of the undefined token. */
export const referenceSearchArguments = (name: string, shape: ReferenceShape, items: IrExpr, needle: IrExpr, payload: () => IrExpr, fresh: () => string): readonly IrExpr[] => {
  const skipHoles = !["SeqIncludes", "SeqIncludesFrom"].includes(name) && !!shape.option && hasSlotPayload(shape.option)
  if (!skipHoles && !shape.slots.length) return [items, needle]
  const key = fresh()
  const i = variable(key)
  const token = tagOf(shape, index(items, i))
  const elemType: IrType = skipHoles ? { kind: "option", inner: intType } : intType
  const body = skipHoles ? choose(variant(index(payload(), i), "Some"), call("Some", token), { kind: "null", isUndefined: true }) : token
  const sequence: IrExpr = { kind: "seqInit", len: length(items), name: key, guard: inBounds(items, i), body, elemType }
  return [sequence, skipHoles ? call("Some", needle) : needle]
}
