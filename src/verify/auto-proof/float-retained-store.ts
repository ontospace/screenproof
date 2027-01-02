// A post-startup premise cannot contradict the live bindings or writes
// observed by the ordinary startup pass. Relate the fresh locations to
// their original locations with a partial bijection, including nested data.
import { constOf } from "./float-terms"
import { equalValues, nullish, type FlowState, type Value } from "./float-model"

export interface Retention {
  readonly reason: string
  readonly prior: FlowState
}

const primitive = (v: Value) => v.kind === "string" || v.kind === "number" || v.kind === "bool" || v.kind === "nil"

export const compatibleStartup = (prior: FlowState, projected: FlowState): boolean => {
  const aliases = new Map<number, number>()
  const bound = new Set<number>()
  const same = (before: Value | undefined, after: Value): boolean => {
    if (!before || before.kind !== after.kind) return false
    if (primitive(after)) {
      const equal = equalValues(before, after, "same")
      return equal !== undefined && constOf(equal) === true
    }
    if (constOf(nullish(before)) !== false || constOf(nullish(after)) !== false) return false
    if (before.kind === "fn" && after.kind === "fn") return before.fn === after.fn && !before.binding?.head.length && !after.binding?.head.length
    if (before.kind === "regex" && after.kind === "regex") return before.source === after.source && before.flags === after.flags
    if (before.kind !== "ref" || after.kind !== "ref") return false
    if (aliases.has(after.id)) return aliases.get(after.id) === before.id
    if (bound.has(before.id)) return false
    aliases.set(after.id, before.id)
    bound.add(before.id)
    const a = prior.heap.get(before.id),
      b = projected.heap.get(after.id)
    if (!a || !b || a.kind !== b.kind || a.namespace !== b.namespace) return false
    if (a.namespace) return true
    for (const obj of [a, b]) {
      if (obj.external || obj.classObject || obj.computed || obj.getters?.size || obj.view || obj.indexes.length || obj.entries.size) return false
    }
    if (a.kind === "array" && (a.length === undefined || b.length === undefined || constOf(a.length) !== a.fields.size || constOf(b.length) !== b.fields.size)) return false
    if (a.kind === "record") {
      // Opaque startup outside this slice can erase an entire object.
      // Retention is conditional in that case, and only for a plain data
      // dictionary with the exact initialization writes in both executions.
      const writes = prior.edits.filter((e) => e.id === before.id)
      const init = projected.edits.filter((e) => e.id === after.id)
      if (writes.length !== init.length || init.length !== b.fields.size) return false
      for (const [i, edit] of writes.entries()) {
        const step = init[i]!
        if (edit.prior || step.prior || edit.key !== step.key || !same(edit.value, step.value)) return false
      }
      if (a.openFields && !b.openFields && a.epoch && !a.fields.size && prior.effects && !b.epoch && b.fields.size > 0 && init.every((e) => primitive(e.value))) return true
    }
    if (a.openFields || b.openFields || a.epoch || b.epoch || a.fields.size !== b.fields.size) return false
    for (const [key, value] of b.fields) if (!same(a.fields.get(key), value)) return false
    return true
  }
  for (const [key, item] of projected.cells) if (!same(prior.cells.get(key), item)) return false
  return true
}
