import type { ObjectState, Value } from "./float-model"
import { ForkStore } from "./float-store"
import type { JsPropertyKey } from "./float-symbols"

export type StoredObject = Omit<Readonly<ObjectState>, "fields" | "entries" | "indexes"> & {
  readonly fields: ReadonlyMap<JsPropertyKey, Value>
  readonly entries: ReadonlyMap<JsPropertyKey, { readonly key: Value; readonly present: import("./float-terms").Term; readonly value: Value }>
  readonly indexes: ReadonlyArray<Readonly<ObjectState["indexes"][number]>>
}

// These versions are read-only. edit() always copies all three
// containers before a write to a shared version, even if no fork
// occurred since an effect cleared it.
export const emptyStorage: Pick<StoredObject, "fields" | "entries" | "indexes"> = {
  fields: new Map(),
  entries: new Map(),
  indexes: [],
}

export class FlowHeap {
  readonly #objects: ForkStore<number, StoredObject>
  readonly #owned = new Set<number>()

  // Stable projection reads share an identity only until the first
  // possible write. Starting a branch preserves that version.
  #observation: object | undefined
  observationVersion(): object {
    return (this.#observation ??= {})
  }
  invalidateObservations(): void {
    this.#observation = undefined
  }
  #exposed: ReadonlySet<number>
  constructor(objects = new ForkStore<number, StoredObject>(), exposed: ReadonlySet<number> = new Set()) {
    this.#exposed = exposed
    this.#objects = objects
  }
  get size(): number {
    return this.#objects.size
  }
  get(id: number): StoredObject | undefined {
    return this.#objects.get(id)
  }
  has(id: number): boolean {
    return this.#objects.has(id)
  }
  externalIds(): ReadonlySet<number> {
    return this.#exposed
  }
  #exposure(id: number, expose: boolean) {
    if (this.#exposed.has(id) === expose) return
    const next = new Set(this.#exposed)
    if (expose) next.add(id)
    else next.delete(id)
    this.#exposed = next
  }
  set(id: number, object: StoredObject): void {
    this.invalidateObservations()
    this.#exposure(id, object.external && !object.archived)
    this.#objects.set(id, object)
    this.#owned.delete(id)
  }
  delete(id: number): void {
    this.invalidateObservations()
    this.#exposure(id, false)
    this.#objects.delete(id)
    this.#owned.delete(id)
  }
  fork(): FlowHeap {
    this.#owned.clear()
    const next = new FlowHeap(this.#objects.fork(), this.#exposed)
    next.#observation = this.#observation
    return next
  }
  // Acquire a branch-local writable object only for the immediate update.
  // Reads, including reads from old array versions, share the original.
  edit(id: number): ObjectState {
    this.invalidateObservations()
    const current = this.#objects.get(id)!
    if (this.#owned.has(id)) return current as ObjectState
    const local = { ...current, fields: new Map(current.fields), entries: new Map(current.entries), indexes: [...current.indexes] }
    this.#objects.set(id, local)
    this.#owned.add(id)
    return local
  }
  // Do not copy fields or Map entries just to clear those copies.
  // An owned version may still have a live write handle, so in that
  // case clear its containers in place as usual.
  clearStorage(id: number): Omit<ObjectState, "fields" | "entries" | "indexes"> {
    this.invalidateObservations()
    const current = this.#objects.get(id)!
    if (this.#owned.has(id)) {
      const local = current as ObjectState
      local.fields.clear()
      local.entries.clear()
      local.indexes.length = 0
      return local
    }
    const local = { ...current, ...emptyStorage }
    this.#objects.set(id, local)
    return local
  }
  changesFrom(other: FlowHeap, into?: Set<number>): Set<number> | undefined {
    // Unsnapshotted objects are owned by just one branch. Forking
    // revokes that ownership before their versions become shared.
    return this.#objects.changesFrom(other.#objects, into)
  }
  [Symbol.iterator](): MapIterator<[number, StoredObject]> {
    return this.#objects.entries()
  }
  keys(): MapIterator<number> {
    return this.#objects.snapshot().keys()
  }
  values(): MapIterator<StoredObject> {
    return this.#objects.values()
  }
}
