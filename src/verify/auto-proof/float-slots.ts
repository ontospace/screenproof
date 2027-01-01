// Lazily partition external heap slots by identity. Two references with the
// same structural type need not be distinct, including across parameters,
// array versions and a previously loaded object field.
import { cloneFlow, equalValues, nullish, value, type ExprFlow, type FloatModel, type FlowState, type Value } from "./float-model"
import { any, not, term, validIndex } from "./float-terms"

const replaceSlot = (state: FlowState, from: number, to: number): void => {
  const change = (v: Value) => (v.kind === "ref" && v.id === from ? value({ kind: "ref", id: to }, v.nil, v.undef) : v)
  for (const [id, object] of state.heap) {
    for (const [name, item] of object.fields) {
      const next = change(item)
      if (next !== item) state.heap.edit(id).fields.set(name, next)
    }
    for (const [i, slot] of object.indexes.entries()) {
      const datum = change(slot.datum)
      if (datum !== slot.datum) state.heap.edit(id).indexes[i] = { index: slot.index, datum }
    }
  }
  state.heap.delete(from)
}

const congruence = (state: FlowState, id: number): void => {
  for (const object of state.heap.values()) {
    if (!object.length) continue
    const slots = object.indexes
    for (let i = slots.length - 1; i >= 0; i--) {
      const { datum, index } = slots[i]!
      if (datum.kind !== "ref" || datum.id !== id) continue
      for (const prior of slots.slice(0, i)) {
        const eq = equalValues(datum, prior.datum, "same")
        if (eq) state.domains.push(any([not(term("eq", index, prior.index)), not(validIndex(index, object.length)), eq]))
      }
    }
  }
}

export const slotCases = async (m: FloatModel, s: FlowState, read: () => Value | Promise<Value>): Promise<ExprFlow[]> => {
  const start = m.nextRef
  const v = await read()
  const paths = [{ state: s, value: v }]
  if (v.kind !== "ref" || v.id < start) return paths
  const slot = s.heap.get(v.id)
  if (!slot?.input || !slot.type) return paths
  const { checker } = m.prog
  for (const [id, other] of s.heap) {
    if (id >= start || !other.input || other.archived || !other.type) continue
    if (other.kind !== slot.kind && slot.kind !== "record") continue
    if (slot.kind === "array" && other.typedArrayKind !== slot.typedArrayKind) continue
    if (!(await checker.isTypeAssignableTo(other.type, slot.type))) {
      if (await checker.isTypeAssignableTo(slot.type, other.type)) s.gaps.add("array slot alias needs intersected field types")
      continue
    }
    if (paths.length >= 16 || s.notes.length >= 16) {
      for (const p of paths) p.state.gaps.add("array slot alias partition budget exhausted")
      break
    }
    const state = cloneFlow(s)
    state.facts.push(not(nullish(v)))
    replaceSlot(state, v.id, id)
    state.notes.push(slot.label + " === " + other.label)
    congruence(state, id)
    paths.push({ state, value: value({ ...v, id }) })
  }
  congruence(s, v.id)
  return paths
}
