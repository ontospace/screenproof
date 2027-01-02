// The right operand of "in" must be an object. For indexed properties its
// HasProperty test consults the current store, including holes after growth.
import { hasIndex } from "./float-array"
import { classAt } from "./float-classes"
import { demand } from "./float-demand"
import { choosePath, one } from "./float-expr"
import { bool, cloneFlow, nullish, OBJECT, type ExprFlow, type FloatModel, type FlowState, type Value } from "./float-model"
import { primitiveKey } from "./float-property-key"
import { literalKey } from "./float-records"
import { choose, constOf, literal, TRUE, validIndex, type Term } from "./float-terms"

const arrayIndex = (key: Value): Term | undefined => {
  if (constOf(nullish(key)) !== false) return
  if (key.kind === "number") return key.scalar
  if (key.kind !== "string" || key.text === undefined || !/^(?:0|[1-9]\d*)$/.test(key.text)) return
  const n = Number(key.text)
  return n < 0xffff_ffff ? literal(n) : undefined
}

export const membership = async (m: FloatModel, s: FlowState, key: Value, recv: Value): Promise<ExprFlow[]> => {
  const fail = async (state: FlowState): Promise<ExprFlow[]> => [{ state, value: OBJECT, thrown: true }]
  demand(s, recv)
  if (primitiveKey(recv)) return await fail(s)
  return await choosePath(s, nullish(recv), fail, async (at) => {
    const unknown = () => m.fresh("property may exist", "Bool", false)
    const o = recv.kind === "ref" ? at.heap.get(recv.id) : undefined
    if (!primitiveKey(key) || recv.kind === "opaque") {
      const reason = "unresolved receiver or property key conversion in HasProperty"
      await m.opaqueEffects(at, reason, [recv, key], false)
      // With a primitive key, every normal completion of HasProperty
      // returns a Boolean. Allow both values and a throwing proxy or
      // non-object receiver, after invalidating all observable state.
      // No execution witness can be inferred from these abstract paths.
      if (!primitiveKey(key)) at.gaps.add(reason)
      at.concrete = false
      return [...(await one(at, bool(unknown()))), ...(await fail(cloneFlow(at)))]
    }
    const name = literalKey(key)
    if (o?.kind === "array" && !o.openFields) {
      if (name === "length") return await one(at, bool(TRUE))
      const index = arrayIndex(key)
      if (index !== undefined) {
        const exists = hasIndex(m, at, recv, index)
        // Out-of-domain numeric keys denote ordinary named properties on
        // Array. Integer-indexed exotic objects cannot own such a key.
        return await one(at, bool(o.typedArrayKind ? exists : choose(validIndex(index, literal(0xffff_ffff)), exists, unknown())))
      }
    }
    if (name !== undefined && o && !o.openFields && !o.computed && !o.type && !o.getters && !classAt(at, recv)) {
      if (o.fields.has(name) && !o.external && o.kind === "record") return await one(at, bool(TRUE))
      if (!o.external && o.kind === "record" && !o.namespace && !o.epoch && !Reflect.has(Object.prototype, name)) return await one(at, bool(false))
    }
    return await one(at, bool(unknown()))
  })
}
