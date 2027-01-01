import type { Scope } from "./replay-quantifiers"
import { displayValue, type Value } from "./replay-values"

type Reference = Extract<Value, object>

/** old(e) observes the graph as it was at entry. An object can have several
 * historical payloads in a nested call, but only one reference identity. */
export const replayHeap = () => {
  const owners = new WeakMap<Reference, Reference>()
  const identity = (v: Value): Value => (v !== null && typeof v === "object" ? (owners.get(v) ?? v) : v)
  const snapshot = (scope: Scope): Scope => {
    const saved = new WeakMap<Reference, Reference>()
    const copy = (v: Value): Value => {
      if (v === null || typeof v !== "object") return v
      const seen = saved.get(v)
      if (seen) return seen
      const save = <T extends Reference>(out: T): T => {
        saved.set(v, out)
        owners.set(out, owners.get(v) ?? v)
        return out
      }
      if (Array.isArray(v)) {
        const out = save<Value[]>([])
        out.length = v.length
        for (const key of Object.keys(v)) out[Number(key)] = copy(v[Number(key)])
        return out
      }
      if (v instanceof Set) {
        const out = save(new Set<Value>())
        for (const item of v) out.add(copy(item))
        return out
      }
      if (v instanceof Map) {
        const out = save(new Map<Value, Value>())
        for (const [k, item] of v) out.set(copy(k), copy(item))
        return out
      }
      const out = save<Record<string, Value>>({})
      for (const [k, item] of Object.entries(v)) Object.defineProperty(out, k, { value: copy(item), enumerable: true, configurable: true, writable: true })
      return out
    }
    return new Map([...scope].map(([name, v]) => [name, copy(v)]))
  }
  const equivalentKey = (items: Value, key: Value): Value => {
    if (key === null || typeof key !== "object") return key
    const keys = items instanceof Map ? items.keys() : Array.isArray(items) ? Object.values(items) : items instanceof Set ? items : []
    for (const k of keys) if (identity(k) === identity(key)) return k
    return key
  }
  return { identity, snapshot, equivalentKey }
}

/** Keep aliases reproducible in displayed arguments. */
export const displayArguments = (names: readonly string[], values: readonly Value[]): string[] => {
  const owners = new Map<Reference, string>()
  const print = (value: Value, path: string): string => {
    if (value === null || typeof value !== "object") return displayValue(value)
    const owner = owners.get(value)
    if (owner) return owner
    owners.set(value, path)
    if (Array.isArray(value) && value.length > 8192) return displayValue(value)
    if (Array.isArray(value) && Object.keys(value).length !== value.length) {
      const entries = Object.entries(value).map(([key, item]) => key + ": " + print(item, path + "[" + key + "]"))
      return "Object.assign(new Array(" + value.length + "), {" + entries.join(", ") + "})"
    }
    if (Array.isArray(value)) return "[" + value.map((v, i) => print(v, path + "[" + i + "]")).join(", ") + "]"
    if (value instanceof Map) {
      const entries = Array.from(value, ([key, item], i) => {
        const keyPath = "Array.from(" + path + ".keys())[" + i + "]"
        const printed = print(key, keyPath)
        const selector = key !== null && typeof key === "object" ? keyPath : printed
        return "[" + printed + ", " + print(item, path + ".get(" + selector + ")") + "]"
      })
      return "new Map([" + entries.join(", ") + "])"
    }
    if (value instanceof Set) return displayValue(value)
    return (
      "{" +
      Object.entries(value)
        .map(([k, v]) => JSON.stringify(k) + ": " + print(v, path + "[" + JSON.stringify(k) + "]"))
        .join(", ") +
      "}"
    )
  }
  return names.map((name, i) => name + " = " + print(values[i], name))
}
