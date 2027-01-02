import { classAt, type ClassField } from "./float-classes"
import { classRefGraph } from "./float-class-graph"
import { sameStore } from "./float-join"
import { cloneFlow, lengthDomain, nullish, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { constOf, keyOfTerm, not, term, ZERO } from "./float-terms"
import type { JsPropertyKey } from "./float-symbols"

type Sort = "number" | "bool" | "unknown"
type Slot = { readonly sort: Sort; readonly literals?: readonly Value[]; readonly nonzero?: boolean }
type Ref = Extract<Value, { kind: "ref" }>
// An unknown call can throw or diverge before the advertised write.
// Offer that transfer to the invariant, but only an effect-complete
// execution can witness the prefix of a later public call.
export const replayableExit = (start: FlowState, exit: FlowState) => exit.concrete && !exit.gaps.size && start.effects === exit.effects
const scalar = (v?: Value): Sort => (v && (v.kind === "number" || v.kind === "bool") && constOf(nullish(v)) === false ? v.kind : "unknown")
const constant = (v: Value) => (v.kind === "number" || v.kind === "bool" ? constOf(v.scalar) : undefined)
const promote = (a: Slot, b: Slot): Slot => {
  if (a.sort !== b.sort) return { sort: "unknown" }
  const nonzero = a.nonzero === true && b.nonzero === true
  if (!a.literals || !b.literals) return { sort: a.sort, nonzero }
  const literals = [...a.literals]
  for (const v of b.literals) if (!literals.some((known) => Object.is(constant(known), constant(v)))) literals.push(v)
  return literals.length <= 4 ? { sort: a.sort, literals, nonzero } : { sort: a.sort, nonzero }
}
const excludesZero = (state: FlowState, v: Value | undefined): boolean => {
  if (v?.kind !== "number") return false
  const predicate = not(term("eq", v.scalar, ZERO))
  if (constOf(predicate) === true) return true
  const keys = new Set([predicate, not(term("eq", ZERO, v.scalar)), not(term("zero", v.scalar))].map(keyOfTerm))
  return state.facts.some((f) => keys.has(keyOfTerm(f)))
}
const changes = (from: FlowState, to: FlowState, before?: Value, next?: Value): Slot => {
  const sort = scalar(before)
  if (sort !== scalar(next)) return { sort: "unknown" }
  const nonzero = sort === "number" && excludesZero(from, before) && excludesZero(to, next)
  if (sort === "unknown" || !before || !next || constant(before) === undefined || constant(next) === undefined) return { sort, nonzero }
  const literals = Object.is(constant(before), constant(next)) ? [before] : [before, next]
  return { sort, literals, nonzero }
}

const remember = <T>(slots: Map<T, Slot>, key: T, kind: Slot): boolean => {
  const old = slots.get(key)
  if (old?.sort === "unknown") return false
  const wide = old ? promote(old, kind) : kind
  if (old && old.sort === wide.sort && old.nonzero === wide.nonzero && old.literals?.length === wide.literals?.length) return false
  slots.set(key, wide)
  return true
}

/** A widening grows only on semantic differences from completed transfers.
 * Unchanged slots keep their constructor values and heap identity. */
export class ClassHistory {
  readonly #cells = new Map<string, Slot>()
  readonly #fields = new Map<number, Map<JsPropertyKey, Slot>>()
  readonly #stores = new Set<number>()
  readonly #persistent: Set<number>
  readonly #bindings: ReadonlySet<string>
  #revision = 0

  static async create(initial: FlowState, self: Ref, moduleBindings?: ReadonlySet<string>): Promise<ClassHistory> {
    const shared = moduleBindings ? [...initial.heap].flatMap(([id, object]) => (object.classObject ? [value({ kind: "ref", id })] : [])) : []
    const roots = [...initial.cells].flatMap(([key, item]) => (!moduleBindings || moduleBindings.has(key) ? [item] : []))
    roots.push(...shared)
    // Foreign code can hold the object itself, even if initialization
    // overwrites all its fields before the first exported call.
    if (moduleBindings) for (const id of initial.escapedRefs) roots.push(value({ kind: "ref", id }))
    const persistent = await classRefGraph(initial, [self, ...roots])
    const bindings = new Set([...initial.cells].flatMap(([key, v]) => (!moduleBindings || moduleBindings.has(key) || (v.kind === "ref" && persistent.has(v.id)) ? [key] : [])))
    return new ClassHistory(initial, self, persistent, bindings)
  }
  private constructor(
    readonly initial: FlowState,
    readonly self: Ref,
    persistent: Set<number>,
    bindings: ReadonlySet<string>
  ) {
    this.#persistent = persistent
    this.#bindings = bindings
  }

  tracksRef(id: number): boolean {
    return this.#persistent.has(id)
  }

  tracksBinding(cell: string): boolean {
    return this.#bindings.has(cell)
  }

  mutable(field: ClassField, owner: Ref, assigned: Value) {
    const prior = this.initial.heap.get(owner.id)?.fields.get(field.name)
    this.#field(owner.id, field.name, changes(this.initial, this.initial, prior, assigned))
  }

  externalAliases(): void {
    for (const id of this.#persistent) {
      if (this.initial.heap.get(id)?.external) this.#stores.add(id)
    }
  }

  async expose(s: FlowState, v: Value, readonlyArray = false): Promise<boolean> {
    let changed = false
    if (v.kind !== "ref" || (v.id === this.self.id && classAt(s, v))) return false
    for (const id of await classRefGraph(s, [v])) {
      const store = s.heap.get(id)
      if (!this.#persistent.has(id) || this.#stores.has(id) || store?.frozen || store?.archived || (id === v.id && readonlyArray && store?.kind === "array")) continue
      this.#stores.add(id)
      changed = true
    }
    if (changed) this.#revision++
    return changed
  }

  #field(ref: number, key: JsPropertyKey, kind: Slot): boolean {
    const map = this.#fields.get(ref) ?? new Map<JsPropertyKey, Slot>()
    this.#fields.set(ref, map)
    return remember(map, key, kind)
  }

  get widened(): boolean {
    return this.#cells.size > 0 || this.#fields.size > 0 || this.#stores.size > 0
  }

  get revision(): number {
    return this.#revision
  }

  /** An opaque write creates an unknown cell or increments the heap
   * version. These are precisely the two top cases in transfer. Join
   * them directly instead of cloning and comparing a discarded heap. */
  interfere({ cells, stores }: { cells: ReadonlySet<string>; stores: ReadonlySet<number> }): void {
    let changed = false
    for (const key of cells) if (this.#bindings.has(key)) changed = remember(this.#cells, key, { sort: "unknown" }) || changed
    for (const id of stores)
      if (this.#persistent.has(id) && !this.#stores.has(id)) {
        this.#stores.add(id)
        changed = true
      }
    if (changed) this.#revision++
  }

  differs(from: FlowState, to: FlowState): boolean {
    for (const key of from.cells.changesFrom(to.cells) ?? this.#bindings) if (this.#bindings.has(key) && from.cells.get(key) !== to.cells.get(key)) return true
    for (const id of from.heap.changesFrom(to.heap) ?? this.#persistent) {
      if (!this.#persistent.has(id)) continue
      const before = from.heap.get(id)
      const after = to.heap.get(id)
      if (before !== after && (!before || !after || !sameStore(before, after))) return true
    }
    return false
  }

  transfer(from: FlowState, to: FlowState): boolean {
    let changed = false
    // Fork deltas include both sides of a branch, including deletions.
    // If compaction detached a snapshot, compare the full retained store.
    for (const key of from.cells.changesFrom(to.cells) ?? this.#bindings) {
      if (!this.#bindings.has(key)) continue
      const before = from.cells.get(key)
      const next = to.cells.get(key)
      if (before !== next) changed = remember(this.#cells, key, changes(from, to, before, next)) || changed
    }
    for (const id of from.heap.changesFrom(to.heap) ?? this.#persistent) {
      if (!this.#persistent.has(id) || this.#stores.has(id)) continue
      const before = from.heap.get(id)
      const next = to.heap.get(id)
      if (before === next || (before && next && sameStore(before, next))) continue
      if (
        !before ||
        !next ||
        before.kind !== "record" ||
        before.classObject !== next.classObject ||
        before.classUnknownFields !== next.classUnknownFields ||
        before.epoch !== next.epoch ||
        before.classInvalidated !== next.classInvalidated ||
        before.computed !== next.computed ||
        before.getters !== next.getters
      ) {
        this.#stores.add(id)
        changed = true
        continue
      }
      for (const name of new Set([...before.fields.keys(), ...next.fields.keys()])) {
        const prior = before.fields.get(name)
        const later = next.fields.get(name)
        if (prior !== later) changed = this.#field(id, name, changes(from, to, prior, later)) || changed
      }
    }
    if (changed) this.#revision++
    return changed
  }

  heads(m: FloatModel): FlowState[] {
    const s = cloneFlow(this.initial)
    s.concrete = false
    const fresh = (label: string, sort: Sort): Value =>
      sort === "unknown" ? m.unknown(label) : value({ kind: sort, scalar: m.fresh(label, sort === "number" ? "Float64" : "Bool", false) })
    for (const id of this.#stores) {
      if (!s.heap.has(id)) continue
      const store = s.heap.edit(id)
      if (store.frozen && store.kind !== "map") continue
      store.epoch++
      if (store.classObject) store.classInvalidated = true
      store.fields.clear()
      store.entries.clear()
      store.indexes.length = 0
      delete store.view
      delete store.computed
      delete store.getters
      delete store.cardinality
      store.mapCleared = false
      if (store.length) {
        store.length = m.fresh(`${store.label}.length after a public call`, "Float64", false)
        store.dense = m.fresh(`${store.label} may have holes after a public call`, "Bool", false)
        s.domains.push(lengthDomain(store.length, store.typedArrayLimit))
      }
    }
    let heads = [s]
    const install = (slot: Slot, label: string, put: (at: FlowState, v: Value) => void) => {
      if (slot.literals && heads.length * slot.literals.length <= 12) {
        heads = heads.flatMap((at) =>
          slot.literals!.map((v) => {
            const fork = cloneFlow(at)
            put(fork, v)
            return fork
          })
        )
        return
      }
      for (const head of heads) {
        const any = fresh(label, slot.sort)
        if (any.kind === "number" && slot.nonzero) head.facts.push(not(term("eq", any.scalar, ZERO)))
        put(head, any)
      }
    }
    for (const [key, kind] of this.#cells) install(kind, `${key.split(":").at(-1)} after a public call`, (at, v) => at.cells.set(key, v))
    for (const [id, fields] of this.#fields) {
      const obj = s.heap.get(id)
      if (!obj || this.#stores.has(id)) continue
      for (const [name, kind] of fields) install(kind, `${obj.label}.${String(name)} after a public call`, (at, v) => at.heap.edit(id).fields.set(name, v))
    }
    return heads
  }
}
