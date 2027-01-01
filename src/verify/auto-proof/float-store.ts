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
}

export class ForkStore<K, V extends object> implements ReadonlyMap<K, V> {
  #parent: Layer<K, V> | undefined
  #changes = new Map<K, Change<V>>()
  #reinserted: Set<K> | undefined
  #size = 0

  get size(): number {
    return this.#size
  }

  get(key: K): V | undefined {
    const changed = this.#changes.get(key)
    if (changed !== undefined) return changed === deleted ? undefined : changed
    for (let layer = this.#parent; layer; layer = layer.parent) {
      const prior = layer.changes.get(key)
      if (prior !== undefined) return prior === deleted ? undefined : prior
    }
    return undefined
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
  changesFrom(other: ForkStore<K, V>): Set<K> | undefined {
    if (this === other) return new Set()
    const parents = new Set<Layer<K, V>>()
    for (let p = this.#parent; p; p = p.parent) parents.add(p)
    let common = other.#parent
    while (common && !parents.has(common)) common = common.parent
    if (common === undefined) return undefined
    const changed = new Set<K>()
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
