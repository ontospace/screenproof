// Cardinality is a heap property, distinct from array length. Reads through
// other references and iterator snapshots must see the same membership state.
import { equalValues, type FloatModel, type FlowState, type ObjectState, type Value } from "./float-model"
import { all, any, choose, constOf, FALSE, literal, not, ONE, term, ZERO, type Term } from "./float-terms"

const count = (m: FloatModel, s: FlowState, label: string, input: boolean): Term => {
  const n = m.fresh(label + ".size", "Float64", input)
  s.domains.push(term("integer", n), term("ge", n, ZERO), not(term("same", n, literal(-0))))
  return n
}

export const cardinality = (m: FloatModel, s: FlowState, o: ObjectState): Term => (o.cardinality ??= count(m, s, o.label, o.input && !o.written && o.epoch === 0))

// Each successful step of a collection constructor inserts at most one
// key. At least the first step inserts one, independently of duplicates.
export const fromIteration = (m: FloatModel, s: FlowState, o: ObjectState, steps: Term) => {
  const n = count(m, s, o.label, false)
  s.domains.push(term("le", n, steps), any([term("zero", steps), term("ge", n, ONE)]))
  o.cardinality = n
}

// On a complete store the pre-state membership test does not have to
// materialize or merge the values associated with the keys.
export const containsKey = (m: FloatModel, o: ObjectState, key: Value) => {
  const alternatives: Term[] = []
  for (const entry of o.entries.values()) {
    if (constOf(entry.present) === false) continue
    const same = equalValues(key, entry.key, "map") ?? m.fresh("collection keys may alias", "Bool", false)
    if (constOf(same) !== false) alternatives.push(all([entry.present, same]))
  }
  return any(alternatives)
}

export const updateCount = (m: FloatModel, s: FlowState, o: ObjectState, present: Term | undefined, insert: boolean) => {
  const n = cardinality(m, s, o)
  const wasPresent = present ?? m.fresh(o.label + " previously occupied", "Bool", false)
  if (constOf(wasPresent) !== false) s.domains.push(any([not(wasPresent), term("ge", n, ONE)]))
  const changes = insert ? not(wasPresent) : wasPresent
  if (constOf(changes) === false) return
  const delta = term(insert ? "plus" : "minus", n, ONE)
  // If the displayed count has already rounded, it cannot identify the
  // exact mathematical predecessor. Keep both monotonicity and the range.
  const safe = term("safe", n)
  let next = delta
  if (constOf(safe) !== true) {
    // The rounded count exists only on the inexact branch. Keep its
    // whole domain there. A small concrete Map needs no invented heap
    // value to replay a deletion through an alias.
    const large = m.fresh(o.label + " after mutation.size", "Float64", false)
    const rounded = all([term("integer", large), term("ge", large, literal(Number.MAX_SAFE_INTEGER)), term(insert ? "ge" : "le", large, n)])
    s.domains.push(any([not(changes), safe, rounded]))
    next = choose(safe, delta, large)
  }
  o.cardinality = choose(changes, next, n)
}

// Require as many distinct keys as have been observed. A missing equality
// relation cannot establish distinctness, so count only forced differences.
export const constrainEntries = (s: FlowState, o: ObjectState) => {
  if (o.cardinality === undefined || o.mapCleared) return
  let lower = ZERO
  const seen: Value[] = []
  for (const entry of o.entries.values()) {
    if (constOf(entry.present) === false) continue
    const distinct = seen.map((prior) => {
      const eq = equalValues(prior, entry.key, "map")
      return eq === undefined ? FALSE : not(eq)
    })
    lower = term("plus", lower, choose(all([entry.present, ...distinct]), ONE, ZERO))
    seen.push(entry.key)
  }
  if (seen.length) s.domains.push(term("le", lower, o.cardinality))
}
