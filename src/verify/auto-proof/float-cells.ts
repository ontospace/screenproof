// A reentrant call invalidates every binding the environment can write.
// Most of these cells are overwritten again before any code reads them.
// Reserve their exact SSA names in the original order, but create a value
// and its three terms only when a transfer actually observes the value.
import type { FloatModel, Value } from "./float-model"
import { ForkStore } from "./float-store"
import type { Term } from "./float-terms"

export const symbolAt = (id: number, label: string, sort: Term["sort"], input: boolean): Term => ({ kind: "symbol", sort, id: "spv_" + id, label, input })
const opaque = (reason: string, input: boolean, truth: number, nil: number, undef: number): Value => ({
  kind: "opaque",
  truth: symbolAt(truth, reason + " truthy", "Bool", input),
  reason,
  nil: symbolAt(nil, reason + " is null", "Bool", input),
  undef: symbolAt(undef, reason + " is undefined", "Bool", input),
})

export const unknownValue = (m: FloatModel, reason: string, input: boolean) => {
  const first = m.nextValue
  m.nextValue += 3
  return opaque(reason, input, first, first + 1, first + 2)
}

type Cause = "shared" | "captured" | "missing" | "joined"
class Invalidation {
  readonly kind = "deferred"
  readonly first: number
  observed?: Value
  constructor(
    m: FloatModel,
    readonly slot: string,
    readonly cause: Cause,
    readonly call?: string
  ) {
    this.first = m.nextValue
    // The ordinary widening transfer joins both presence bits before
    // constructing the unknown payload. Its own presence bits are then
    // overwritten. Keep the same five names, even on another fork.
    m.nextValue += cause === "joined" ? 5 : 3
  }
  read(): Value {
    if (this.observed) return this.observed
    const { first, slot, cause } = this
    if (cause === "joined") return (this.observed = opaque(slot, false, first + 2, first, first + 1))
    const reason =
      cause === "missing"
        ? "conditional binding " + slot
        : cause === "captured"
          ? "captured variable " + slot.split(":").at(-1) + " after " + this.call
          : "live module binding after reentry: " + slot.split(":").at(-1)
    return (this.observed = opaque(reason, false, first, first + 1, first + 2))
  }
}
export type Cell = Value | Invalidation
export const contentsOf = (entry: Cell): Value => (entry.kind === "deferred" ? entry.read() : entry)

// Each deferred entry is unique to a write. Sharing that entry across
// forks shares its value identity too. Deletion, re-insertion and forks
// retain the order and isolation of the underlying persistent store.
export class CellStore implements ReadonlyMap<string, Value> {
  constructor(readonly raw = new ForkStore<string, Cell>()) {}
  invalidate(m: FloatModel, key: string, cause: Cause, call?: string): void {
    this.raw.set(key, new Invalidation(m, key, cause, call))
  }
  get size(): number {
    return this.raw.size
  }
  get(key: string): Value | undefined {
    const cell = this.raw.get(key)
    return cell && contentsOf(cell)
  }
  has(key: string): boolean {
    return this.raw.has(key)
  }
  set(key: string, v: Value): this {
    // The raw identity of an observed invalidation remains its write
    // record. Assigning that identical payload back is still a no-op.
    // A false change here can reorder later joins across a fork.
    if (v.kind === "opaque") {
      const prior = this.raw.get(key)
      if (prior?.kind === "deferred" && prior.observed === v) return this
    }
    this.raw.set(key, v)
    return this
  }
  delete(key: string): boolean {
    return this.raw.delete(key)
  }
  clear(): void {
    this.raw.clear()
  }
  fork(): CellStore {
    return new CellStore(this.raw.fork())
  }
  changesFrom(other: CellStore): Set<string> | undefined {
    return this.raw.changesFrom(other.raw)
  }
  snapshot(): ReadonlyMap<string, Value> {
    const values = new Map<string, Value>()
    for (const [key, entry] of this.raw.snapshot()) values.set(key, contentsOf(entry))
    return values
  }
  keys(): MapIterator<string> {
    return this.raw.keys()
  }
  entries(): MapIterator<[string, Value]> {
    return this.snapshot().entries()
  }
  values(): MapIterator<Value> {
    return this.snapshot().values()
  }
  [Symbol.iterator](): MapIterator<[string, Value]> {
    return this.entries()
  }
  forEach(callback: (v: Value, k: string, map: ReadonlyMap<string, Value>) => void, thisArg?: unknown): void {
    for (const [k, v] of this) callback.call(thisArg, v, k, this)
  }
}
