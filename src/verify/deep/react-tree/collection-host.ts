import { arrayValue, heapAlloc, knownArray } from "../../react/bindings"
import { propertyEntries } from "../../react/expressions"
import { done, gap, literal, UNDEFINED, type Outcome, type Primitive, type RunState, type Value } from "../../react/model"
import { concrete } from "../../react/values"
import type { TsNode } from "../../ast-utils"

type Data = Primitive | Data[] | { [key: string]: Data }
const OBJECT = Symbol("unresolved JS data")

const fromValue = (state: RunState, raw: Value, seen = new Set<string>(), depth = 0): Data | typeof OBJECT => {
  const value = concrete(raw)
  if (value.kind === "literal") return value.value
  if (value.kind !== "heap" || (value.type !== "object" && value.type !== "array") || seen.has(value.id) || depth >= 16) return OBJECT
  const next = new Set([...seen, value.id])
  const array = knownArray(state, value)
  if (array !== undefined) {
    const result: Data[] = []
    for (const element of array) {
      const data = fromValue(state, element, next, depth + 1)
      if (data === OBJECT) return OBJECT
      result.push(data)
    }
    return result
  }
  const result = Object.create(null) as Record<string, Data>
  const props = propertyEntries(state, value)
  if (props === undefined) return OBJECT
  for (const [key, prop] of props) {
    if (key.startsWith("@@screenproof/")) return OBJECT
    const data = fromValue(state, prop, next, depth + 1)
    if (data === OBJECT) return OBJECT
    result[key] = data
  }
  return result
}

const toValue = (state: RunState, value: Data): Value => {
  if (Array.isArray(value))
    return arrayValue(
      state,
      value.map((v) => toValue(state, v))
    )
  if (value === null || typeof value !== "object") return literal(value)
  return heapAlloc(
    state,
    "object",
    Object.entries(value).map(([key, field]) => [key, toValue(state, field)])
  )
}

export const collectionHostCall = (s: RunState, n: TsNode, name: string, args: readonly Value[], receiver?: Value): readonly Outcome<Value>[] | undefined => {
  const first = concrete(args[0] ?? UNDEFINED)
  if (name === "member:trim" && receiver?.kind === "literal" && typeof receiver.value === "string") return done(s, literal(receiver.value.trim()))
  if (name === "global:Array.from" && first.kind === "heap" && first.type === "object" && propertyEntries(s, first)?.every(([key]) => key !== "length") === true)
    return done(s, arrayValue(s, []))
  if (name === "global:Object.entries" || name === "global:Object.keys") {
    const entries = propertyEntries(s, first)
    if (entries === undefined) {
      gap(s, n, "Object property enumeration is unresolved.")
      return done(s, UNDEFINED)
    }
    const keys = Object.keys(Object.fromEntries(entries))
    const fields = new Map(entries)
    return done(
      s,
      arrayValue(
        s,
        keys.map((key) => (name.endsWith(".keys") ? literal(key) : arrayValue(s, [literal(key), fields.get(key)!])))
      )
    )
  }
  if (name === "global:Object.fromEntries") {
    const array = knownArray(s, first)
    if (array === undefined) {
      gap(s, n, "Object.fromEntries has an unresolved iterator.")
      return done(s, UNDEFINED)
    }
    const fields = new Map<string, Value>()
    for (const item of array) {
      const pair = knownArray(s, item)
      const key = concrete(pair?.[0] ?? UNDEFINED)
      if (pair === undefined || key.kind !== "literal") {
        gap(s, n, "Object.fromEntries encountered an unresolved key or tuple.")
        return done(s, UNDEFINED)
      }
      fields.set(String(key.value), pair[1] ?? UNDEFINED)
    }
    return done(s, heapAlloc(s, "object", [...fields]))
  }
  if (name === "global:JSON.parse") {
    if (first.kind !== "literal" || typeof first.value !== "string" || args.length > 1) {
      gap(s, n, "JSON.parse input or reviver is unresolved.")
      return done(s, UNDEFINED)
    }
    try {
      return done(s, toValue(s, JSON.parse(first.value) as Data))
    } catch {
      return [{ kind: "throw", state: s, value: literal("Invalid JSON") }]
    }
  }
  if (name === "global:JSON.stringify" || name === "global:structuredClone") {
    const plain = fromValue(s, first)
    if (plain === OBJECT || args.length > 1) {
      gap(s, n, "Serialization or clone input is outside the finite plain-data model.")
      return done(s, UNDEFINED)
    }
    try {
      return done(s, name === "global:JSON.stringify" ? literal(JSON.stringify(plain)) : toValue(s, structuredClone(plain)))
    } catch {
      return [{ kind: "throw", state: s, value: literal("Invalid serialization") }]
    }
  }
  return undefined
}
