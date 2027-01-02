import { namespaceExportValues } from "./float-class-exports"
import { invalidateShared } from "./float-reentry"
import { capturedCells, classRefGraph } from "./float-class-graph"
import { value, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"
import { TRUE } from "./float-terms"
import { lengthDomain } from "./float-types"
import type { StoredObject } from "./float-heap-store"

interface EscapePlan {
  readonly fns: Set<Fn>
  readonly reads: Set<string>
  readonly writes: Set<string>
}

// Cache only symbol dependencies. Cell contents must be read from the
// current branch even if it inherited the same set of retained handlers.
const retained = new WeakMap<ReadonlySet<Fn>, EscapePlan>()
const captureGraph = async (m: FloatModel, s: FlowState, roots: Value[]) => {
  const initial = retained.get(s.escapedFns)
  let work: EscapePlan | undefined
  const lexical = s.escapedFns.size > 8 ? s.cells.snapshot() : s.cells
  const collect = (key: string, values: Value[]) => {
    const v = lexical.get(key)
    if (v && (v.kind === "fn" || v.kind === "ref")) values.push(v)
  }
  const expand = async (fn: Fn): Promise<Value[]> => {
    if ((work ?? initial)?.fns.has(fn)) return []
    const plan = (work ??= { fns: new Set(initial?.fns), reads: new Set(initial?.reads), writes: new Set(initial?.writes) })
    const todo = [fn],
      values: Value[] = []
    for (let i = 0; i < todo.length; i++) {
      const next = todo[i]!
      if (plan.fns.has(next)) continue
      plan.fns.add(next)
      const cells = await capturedCells(m, next)
      for (const key of m.writes.get(next) ?? []) if (cells.has(key)) plan.writes.add(key)
      for (const edge of m.callEdges.get(next) ?? []) if (!plan.fns.has(edge)) todo.push(edge)
      for (const edge of m.callbacks.get(next) ?? []) if (!plan.fns.has(edge)) todo.push(edge)
      for (const key of cells) {
        if (plan.reads.has(key)) continue
        plan.reads.add(key)
        collect(key, values)
      }
    }
    return values
  }
  if (initial) for (const key of initial.reads) collect(key, roots)
  else for (const fn of s.escapedFns) for (const v of await expand(fn)) roots.push(v)
  const reachable = await classRefGraph(s, roots, expand)
  const plan: EscapePlan | undefined = work ?? initial
  if (plan && plan !== initial) {
    s.escapedFns = plan.fns
    retained.set(s.escapedFns, plan)
  }
  return { reachable, written: plan?.writes }
}

const effectTargets = async (m: FloatModel, s: FlowState, callbacks: readonly Value[], reachableOnly: boolean) => {
  const roots = [...callbacks]
  // Retain alias edges across calls. An object reachable through an external
  // input can escape even if it was never passed as a top-level argument.
  const outside = s.heap.externalIds()
  for (const id of outside) roots.push(value({ kind: "ref", id }))
  if (!reachableOnly) for (const id of s.escapedRefs) if (!outside.has(id) && s.heap.has(id) && !s.heap.get(id)?.archived) roots.push(value({ kind: "ref", id }))
  const namespaces = new Set<import("../../lang/ts").Symbol>()
  for (const item of roots) {
    const ns = item.kind === "ref" ? s.heap.get(item.id)?.namespace : undefined
    if (ns && !namespaces.has(ns)) {
      namespaces.add(ns)
      roots.push(...(await namespaceExportValues(m, s, ns)))
    }
  }
  // A retained handler can call a captured callback, register another
  // closure, or mutate a captured object after the initiating call returns.
  // Resolve identities before invalidating any bindings.
  return await captureGraph(m, s, roots)
}
const writable = (o: StoredObject) => !o.archived && (o.classObject !== undefined || !o.frozen || o.kind === "map")

/** Class induction needs only the cells and object versions an
 * arbitrary reentrant call invalidates. Resolve the same alias closure
 * as the ordinary call. The callback-retention update stays local. */
export const externalWrites = async (m: FloatModel, s: FlowState) => {
  const { reachable, written } = await effectTargets(m, { ...s }, [], false)
  const cells = new Set(written)
  for (const key of m.sharedBindings) cells.add(key)
  for (const key of cells) if (!s.cells.has(key)) cells.delete(key)
  for (const id of reachable) {
    const object = s.heap.get(id)
    if (!object || !writable(object)) reachable.delete(id)
  }
  return { cells, stores: reachable }
}

export const opaqueEffects = async (
  m: FloatModel,
  s: FlowState,
  reason: string,
  callbacks: readonly Value[],
  allowWitness: boolean,
  reachableOnly: boolean,
  reentrant = true
): Promise<void> => {
  s.effects++
  s.heap.invalidateObservations()
  const { reachable, written } = await effectTargets(m, s, callbacks, reachableOnly)
  for (const key of written ?? []) if (s.cells.has(key)) s.cells.set(key, m.unknown(`captured variable ${key.split(":").at(-1)} after ${reason}`))
  let escaped: Set<number> | undefined
  for (const id of reachable) {
    const prior = s.heap.get(id)
    if (!prior || prior.archived) continue
    if (!s.escapedRefs.has(id)) (escaped ??= new Set(s.escapedRefs)).add(id)
    if (!writable(prior)) continue
    const object = s.heap.edit(id)
    if (object.classObject) object.classInvalidated = true
    delete object.view
    delete object.enumeration
    object.fields.clear()
    delete object.computed
    delete object.getters
    object.entries.clear()
    object.indexes.length = 0
    object.epoch++
    delete object.cardinality
    object.mapCleared = false
    if (object.kind === "array") {
      object.dense = object.typedArrayKind ? TRUE : m.fresh(`${object.label} is dense after ${reason}`, "Bool", allowWitness && object.input)
      object.length = m.fresh(`${object.label}.length after ${reason}`, "Float64", allowWitness && object.input)
      s.domains.push(lengthDomain(object.length, object.typedArrayLimit))
    }
  }
  if (escaped) s.escapedRefs = escaped
  if (reentrant) invalidateShared(m, s)
}
