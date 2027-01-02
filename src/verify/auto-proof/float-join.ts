// Exact SSA joins. Only sibling states admitted by disjoint predicates
// can share a store. The join preserves heap identities and effect history.
import { cloneFlow, equalValues, selectValue, type FlowState, type Flow, type ExprFlow, type Value } from "./float-model"
import type { StoredObject } from "./float-heap-store"
import { all, any, choose, constOf, type Term } from "./float-terms"

const sameItems = <T>(a: readonly T[], b: readonly T[]) => a.length === b.length && a.every((x, i) => x === b[i])
const sameMap = <K, V>(a: ReadonlyMap<K, V>, b: ReadonlyMap<K, V>) => {
  if (a === b) return true
  if (a.size !== b.size) return false
  for (const [key, value] of a) if (b.get(key) !== value) return false
  return true
}
const sameSet = <T>(a: ReadonlySet<T>, b: ReadonlySet<T>) => a === b || (a.size === b.size && [...a].every((v) => b.has(v)))
const sameShape = (a: StoredObject, b: StoredObject) =>
  a.kind === b.kind &&
  a.classObject === b.classObject &&
  a.classMembers === b.classMembers &&
  a.classInvalidated === b.classInvalidated &&
  a.classOpenDispatch === b.classOpenDispatch &&
  a.classInitializing === b.classInitializing &&
  a.classUnknownFields === b.classUnknownFields &&
  a.epoch === b.epoch &&
  a.view === b.view &&
  a.dense === b.dense &&
  a.length === b.length &&
  a.frozen === b.frozen &&
  a.written === b.written &&
  a.mapCleared === b.mapCleared &&
  a.mapOrderKnown === b.mapOrderKnown &&
  a.additionalTypes === b.additionalTypes &&
  a.enumeration === b.enumeration &&
  a.live === b.live &&
  a.getters === b.getters &&
  a.openFields === b.openFields &&
  a.computed === b.computed &&
  sameMap(a.fields, b.fields) &&
  sameItems(a.indexes, b.indexes)

const sameEntryKeys = (a: StoredObject, b: StoredObject) => {
  if (a.entries === b.entries) return true
  if (a.entries.size !== b.entries.size) return false
  const right = b.entries.keys()
  for (const key of a.entries.keys()) if (key !== right.next().value) return false
  return true
}
export const sameStore = (a: StoredObject, b: StoredObject) =>
  a === b || (a.cardinality === b.cardinality && sameShape(a, b) && sameMap(a.entries, b.entries) && (a.kind !== "map" || sameEntryKeys(a, b)))

const compatible = (a: FlowState, b: FlowState) =>
  a.jobs === b.jobs &&
  (a.unresolvedImports === b.unresolvedImports || (a.unresolvedImports && b.unresolvedImports && sameSet(a.unresolvedImports, b.unresolvedImports))) &&
  a.startupProjection === b.startupProjection &&
  a.heap.size === b.heap.size &&
  a.cells.size === b.cells.size &&
  a.catchDepth === b.catchDepth &&
  a.effects === b.effects &&
  a.concrete === b.concrete &&
  sameItems(a.edits, b.edits) &&
  a.domains.sameAs(b.domains) &&
  sameItems(a.loopFacts, b.loopFacts) &&
  sameItems(a.notes, b.notes) &&
  sameSet(a.gaps, b.gaps) &&
  sameSet(a.escapedFns, b.escapedFns) &&
  sameSet(a.escapedRefs, b.escapedRefs)

const mergeValue = (branch: Term, a: Value, b: Value): Value | undefined => {
  if (a === b) return a
  if (a.kind === "ref" && b.kind === "ref" && a.id !== b.id) return
  return selectValue(branch, a, b)
}

const joinMap = (when: Term, a: StoredObject, b: StoredObject): StoredObject | undefined => {
  if (a.kind !== "map" || a.mapOrderKnown === false || !sameShape(a, b) || !sameEntryKeys(a, b)) return
  // Both arms keep the same ordered key positions. Join their presence and
  // contents at those positions without conflating different object keys.
  const entries = new Map(a.entries)
  for (const [token, left] of a.entries) {
    const right = b.entries.get(token)!
    if (left === right) continue
    if (left.key !== right.key && constOf(equalValues(left.key, right.key, "map")) !== true) return
    const v = mergeValue(when, left.value, right.value)
    if (v === undefined) return
    entries.set(token, { key: left.key, present: choose(when, left.present, right.present), value: v })
  }
  if (a.cardinality === b.cardinality) return { ...a, entries }
  if (a.cardinality === undefined || b.cardinality === undefined) return
  return { ...a, entries, cardinality: choose(when, a.cardinality, b.cardinality) }
}

const joinStores = (when: Term, a: FlowState, b: FlowState): ReadonlyMap<number, StoredObject> | undefined => {
  const updates = new Map<number, StoredObject>()
  const changed = a.heap.changesFrom(b.heap) ?? [...a.heap].map(([id]) => id)
  for (const id of changed) {
    const left = a.heap.get(id)
    const right = b.heap.get(id)
    if (left === right) continue
    if (!left || !right) return
    if (sameStore(left, right)) continue
    const merged = joinMap(when, left, right)
    if (merged === undefined) return
    updates.set(id, merged)
  }
  return updates
}
type Path = Flow | ExprFlow
const merge = <T extends Path>(a: T, b: T): T | undefined => {
  if (("completion" in a && "completion" in b && (a.completion !== b.completion || a.label !== b.label)) || "thrown" in a !== "thrown" in b) return
  const s = a.state,
    t = b.state
  const f = s.facts,
    g = t.facts
  if (!f.length || !g.length || f === g) return
  let i = 0
  while (i < Math.min(f.length, g.length) && f[i] === g[i]) i++
  if (i === f.length || i === g.length || constOf(all([f[i]!, g[i]!])) !== false || !compatible(s, t)) return
  const when = f[i]!
  const updates = joinStores(when, s, t)
  if (updates === undefined) return
  const hasResult = a.value !== undefined || b.value !== undefined
  const v = a.value && b.value ? mergeValue(when, a.value, b.value) : undefined
  if (hasResult && !v) return
  const cells = s.cells.fork()
  for (const k of s.cells.changesFrom(t.cells) ?? s.cells.keys()) {
    const left = s.cells.get(k)
    const right = t.cells.get(k)
    if (!left || !right) {
      if (left !== right) return
      continue
    }
    const joined = mergeValue(when, left, right)
    if (!joined) return
    cells.set(k, joined)
  }
  const state = cloneFlow(s)
  for (const [id, object] of updates) state.heap.set(id, object)
  state.facts.length = i
  if (i + 1 < f.length || i + 1 < g.length) state.facts.push(any([all(f.slice(i)), all(g.slice(i))]))
  return { ...a, state: { ...state, cells }, ...(v ? { value: v } : {}) }
}

// Sequences of forked states naturally arrive in depth-first order. Keep
// a pre-order stack and repeatedly close the innermost sibling pair.
export const joinPaths = <T extends Path>(paths: T[]): T[] => {
  if (paths.length < 2) return paths
  const out: T[] = []
  for (const path of paths) {
    let current = path
    while (out.length) {
      const joined = merge(out.at(-1)!, current)
      if (!joined) break
      out.pop()
      current = joined
    }
    out.push(current)
  }
  return out
}
