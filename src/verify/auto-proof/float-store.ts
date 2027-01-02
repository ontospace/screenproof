// Forks share the untouched part of a symbolic store. Each branch owns its
// writes, including deletes. A bounded chain keeps point reads predictable.
const deleted = Symbol("deleted store entry")
type Change<V> = V | typeof deleted
interface Layer<K, V> {
  readonly parent: Layer<K, V> | undefined
  readonly changes: ReadonlyMap<K, Change<V>>
  readonly reinserted: ReadonlySet<K> | undefined
  readonly depth: number
  readonly base: ReadonlyMap<K, V>
  readonly updates: number
  misses: number
  // This layer and all its ancestors are immutable. A point lookup
  // index never supplies enumeration order or replaces the change log.
  indexed?: ReadonlyMap<K, Change<V>>
}

const latestWrites = <K, V>(head: Layer<K, V>): ReadonlyMap<K, Change<V>> => {
  const latest = new Map<K, Change<V>>()
  for (let next: Layer<K, V> | undefined = head; next?.parent; next = next.parent) {
    for (const [key, val] of next.indexed ?? next.changes) if (!latest.has(key)) latest.set(key, val)
    if (next.indexed) break
  }
  return latest
}

// Project a fixed, pure predicate over the current entries. A sealed
// layer has the same selected bindings at every use. Reapply each fork's
// writes (including tombstones) before returning its selection. Order is
// deliberately unspecified, since the caller supplies the dependency order.
export class StoreSelection<K, V extends object> {
  readonly #known = new WeakMap<Layer<K, V>, ReadonlyMap<K, V>>()
  constructor(readonly keep: (key: K, value: V) => boolean) {}
  #apply(prior: ReadonlyMap<K, V>, changes: ReadonlyMap<K, Change<V>>): ReadonlyMap<K, V> {
    let next: Map<K, V> | undefined
    for (const [key, entry] of changes) {
      if (entry === deleted || !this.keep(key, entry)) {
        if (prior.has(key)) (next ??= new Map(prior)).delete(key)
      } else if (prior.get(key) !== entry) (next ??= new Map(prior)).set(key, entry)
    }
    return next ?? prior
  }
  #sealed(layer: Layer<K, V>): ReadonlyMap<K, V> {
    const known = this.#known.get(layer)
    if (known) return known
    const selected = this.#apply(layer.parent ? this.#sealed(layer.parent) : new Map(), layer.changes)
    this.#known.set(layer, selected)
    return selected
  }
  read(parent: Layer<K, V> | undefined, writes: ReadonlyMap<K, Change<V>>): ReadonlyMap<K, V> {
    return this.#apply(parent ? this.#sealed(parent) : new Map(), writes)
  }
}

export class ForkStore<K, V extends object> implements ReadonlyMap<K, V> {
  #parent: Layer<K, V> | undefined
  #changes = new Map<K, Change<V>>()
  #reinserted: Set<K> | undefined
  #size = 0

  selected(view: StoreSelection<K, V>): ReadonlyMap<K, V> {
    return view.read(this.#parent, this.#changes)
  }

  get size(): number {
    return this.#size
  }

  get(key: K): V | undefined {
    const changed = this.#changes.get(key)
    if (changed !== undefined) return changed === deleted ? undefined : changed
    const head = this.#parent
    if (!head) return
    // Native integer keys in the object heap are already cheap probes.
    // Avoid building another Map per fork for these transient stores.
    if (typeof key !== "string") {
      for (let layer: Layer<K, V> | undefined = head; layer; layer = layer.parent) {
        const prior = layer.changes.get(key)
        if (prior !== undefined) return prior === deleted ? undefined : prior
      }
      return
    }
    // Charge construction against past parent-map probes. Short-lived
    // lexical forks keep the sparse log until a repeated read pays for
    // indexing it. Siblings share only sealed parent state.
    if (!head.indexed && head.depth > 2 && head.misses >= head.updates) head.indexed = latestWrites(head)
    let layer = head
    for (; layer.parent; layer = layer.parent) {
      const prior = (layer.indexed ?? layer.changes).get(key)
      if (prior !== undefined) return prior === deleted ? undefined : prior
      if (layer.indexed) break
    }
    if (layer !== head) head.misses += head.depth - layer.depth
    return head.base.get(key)
  }

  has(key: K): boolean {
    return this.get(key) !== undefined
  }

  set(key: K, value: V): this {
    const previous = this.get(key)
    if (previous === value) return this
    if (previous === undefined) {
      this.#size++
      if (this.#changes.get(key) === deleted) {
        this.#changes.delete(key)
        const reinserted = (this.#reinserted ??= new Set())
        reinserted.add(key)
      }
    }
    this.#changes.set(key, value)
    return this
  }

  delete(key: K): boolean {
    if (!this.has(key)) return false
    if (this.#parent) this.#changes.set(key, deleted)
    else this.#changes.delete(key)
    this.#size--
    return true
  }

  clear(): void {
    this.#parent = undefined
    this.#changes = new Map()
    this.#reinserted = undefined
    this.#size = 0
  }

  fork(): ForkStore<K, V> {
    if (this.#changes.size > 0) {
      if ((this.#parent?.depth ?? 0) >= 24) {
        this.#changes = this.#materialize()
        this.#parent = undefined
        this.#reinserted = undefined
      }
      this.#parent = {
        parent: this.#parent,
        changes: this.#changes,
        // There are no tombstones in the root. It is immutable as soon as
        // it becomes a layer, so a snapshot can copy the native Map directly.
        base: this.#parent?.base ?? (this.#changes as Map<K, V>),
        reinserted: this.#reinserted,
        depth: (this.#parent?.depth ?? 0) + 1,
        updates: this.#parent ? this.#parent.updates + this.#changes.size : 0,
        misses: 0,
      }
      this.#changes = new Map()
      this.#reinserted = undefined
    }
    const result = new ForkStore<K, V>()
    result.#parent = this.#parent
    result.#size = this.#size
    return result
  }

  // Undefined means the two stores have no shared ancestor to compare.
  // Accumulating directly in the caller's set preserves first-write
  // order when a join visits more than two related branches.
  changesFrom(other: ForkStore<K, V>, changed = new Set<K>()): Set<K> | undefined {
    if (this === other) return changed
    // Advance the deeper branch to the same depth, then walk both
    // parent links in lockstep. Different immutable bases cannot join.
    let common = this.#parent
    let peer = other.#parent
    if (!common || !peer || common.base !== peer.base) return undefined
    while (common.depth > peer.depth) common = common.parent!
    while (peer.depth > common.depth) peer = peer.parent!
    while (common !== peer && common && peer) {
      common = common.parent
      peer = peer.parent
    }
    if (common === undefined) return undefined
    for (const store of [this, other]) {
      const tail: Layer<K, V>[] = []
      for (let p = store.#parent; p && p !== common; p = p.parent) tail.push(p)
      for (const layer of tail.reverse()) for (const key of layer.changes.keys()) changed.add(key)
      for (const key of store.#changes.keys()) changed.add(key)
    }
    return changed
  }

  #materialize(): Map<K, V> {
    if (!this.#parent) return new Map(this.#changes as Map<K, V>)
    const result = new Map(this.#parent.base)
    const apply = (changes: ReadonlyMap<K, Change<V>>, reinserted: ReadonlySet<K> | undefined) => {
      for (const [key, value] of changes) {
        if (value === deleted || reinserted?.has(key)) result.delete(key)
        if (value !== deleted) result.set(key, value)
      }
    }
    const ancestry: Layer<K, V>[] = []
    for (let p: Layer<K, V> | undefined = this.#parent; p?.parent; p = p.parent) ancestry.push(p)
    for (const layer of ancestry.reverse()) apply(layer.changes, layer.reinserted)
    apply(this.#changes, this.#reinserted)
    return result
  }

  snapshot(): ReadonlyMap<K, V> {
    if (this.#parent?.depth === 1 && !this.#changes.size) return this.#parent.base
    return this.#materialize()
  }

  entries(): MapIterator<[K, V]> {
    return this.#materialize().entries()
  }
  keys(): MapIterator<K> {
    return this.#materialize().keys()
  }
  values(): MapIterator<V> {
    return this.#materialize().values()
  }
  [Symbol.iterator](): MapIterator<[K, V]> {
    return this.entries()
  }
  forEach(callback: (value: V, key: K, map: ReadonlyMap<K, V>) => void, thisArg?: unknown): void {
    for (const [key, value] of this) callback.call(thisArg, value, key, this)
  }
}
