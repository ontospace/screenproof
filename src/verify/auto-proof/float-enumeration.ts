import { everyAsync, someAsync } from "../../lang/ts/async"
import { cardinality, constrainEntries } from "./float-cardinality"
import { readIndexed } from "./float-array"
import { lengthDomain, lengthsOf, nullish, num, textValue, value, type FloatModel, type FlowState, type Value } from "./float-model"
import type { StoredObject } from "./float-heap-store"
import { all, FALSE, constOf, literal, ONE, term, ZERO, type Term } from "./float-terms"
import { enumerableClassFields, publicClassKey } from "./float-classes"
import { keyValue, type JsPropertyKey } from "./float-symbols"

type Method = "keys" | "values" | "entries"
export type Enumeration = {
  readonly method: Method
  readonly domain: "property" | "ownKey" | "array" | "map" | "string"
  readonly source?: Value
  readonly live?: { id: number; epoch: number }
}

export const tuple = (m: FloatModel, s: FlowState, name: string, items: readonly Value[]) =>
  m.allocate(s, "array", name, {
    length: literal(items.length),
    fields: new Map(items.map((v, i) => [String(i), v])),
  })

const sample = (m: FloatModel, s: FlowState, kind: Method, key: Value, item: Value): Value => (kind === "keys" ? key : kind === "values" ? item : tuple(m, s, "entry", [key, item]))

export const enumeratedSlot = async (m: FloatModel, s: FlowState, source: Enumeration, index: Term): Promise<Value> => {
  if (source.domain === "array" && source.source) {
    return sample(m, s, source.method, num(index), await readIndexed(m, s, source.source, index))
  }
  if (source.domain === "string") {
    const size = m.fresh("UTF-16 units in iterated code point", "Float64", false)
    s.domains.push(term("or", term("eq", size, ONE), term("eq", size, literal(2))))
    return value({ kind: "string", key: "codePoint:" + m.nextValue, length: size })
  }
  if (source.domain === "ownKey") return value(m.unknown("own string or symbol key"), FALSE, FALSE)
  const key = source.domain === "property" ? await m.fromType(s, await m.prog.checker.getStringType(), "enumerated key", false) : m.unknown("iterated Map key")
  return sample(m, s, source.method, key, m.unknown("enumerated value"))
}

const integerKeys = (a: string, b: string): number => {
  const asIndex = (x: string) => (String(Number(x)) === x && Number.isInteger(Number(x)) && Number(x) >= 0 && Number(x) < 0xffff_ffff ? Number(x) : 0xffff_ffff)
  return asIndex(a) - asIndex(b)
}

const knownFields = (m: FloatModel, s: FlowState, v: Value): Map<JsPropertyKey, Value> | undefined => {
  if (constOf(nullish(v)) === true || v.kind === "number" || v.kind === "bool" || v.kind === "symbol") return new Map()
  if (v.kind === "string" && v.text !== undefined && v.text.length <= 256) return new Map(v.text.split("").map((u, i) => [String(i), textValue(u)]))
  const store = v.kind === "ref" ? s.heap.get(v.id) : undefined
  if (!store || store.external || store.openFields || store.computed || store.epoch || store.getters?.size) return
  if (store.kind === "array") {
    const n = constOf(store.length)
    if (typeof n !== "number" || n > 256 || store.view || (store.fields.size < n && store.slots?.end !== n)) return
  }
  if (store.classObject) {
    if (store.classInvalidated || store.classOpenDispatch || store.classObject.definition.reason || store.classObject.definition.unknownKeys.length) return
    return enumerableClassFields(store)
  }
  const entries = new Map([...store.fields].filter(([k]) => store.kind !== "array" || typeof k === "symbol" || !store.holes?.includes(Number(k))))
  return entries
}

export const enumerateObject = (m: FloatModel, s: FlowState, v: Value, method: Method, label: string): Value => {
  const entries = knownFields(m, s, v)
  if (entries) {
    const items = [...entries.keys()]
      .filter((key): key is string => typeof key === "string")
      .sort(integerKeys)
      .map((k) => sample(m, s, method, textValue(k), entries.get(k)!))
    return tuple(m, s, label, items)
  }
  const length = m.fresh(label + ".length", "Float64", false)
  s.domains.push(lengthDomain(length))
  if (v.kind === "ref" && method !== "keys" && s.heap.get(v.id)?.getters?.size) s.gaps.add("enumeration may invoke an accessor")
  return m.allocate(s, "array", label, { length, enumeration: { method, domain: "property" } })
}

const iteratedMap = (m: FloatModel, s: FlowState, id: number, store: StoredObject, method: Method): Value => {
  const live = { id, epoch: store.epoch }
  const values = [...store.entries.values()]
  if (store.mapCleared && store.mapOrderKnown !== false && values.every((e) => constOf(e.present) !== undefined)) {
    const entries = values.filter((e) => constOf(e.present) === true)
    const items = entries.map((e) => sample(m, s, method, e.key, e.value))
    const result = tuple(m, s, store.label + " iterator", items)
    if (result.kind === "ref") s.heap.edit(result.id).live = live
    return result
  }
  const o = s.heap.edit(id)
  const length = cardinality(m, s, o)
  constrainEntries(s, o)
  return m.allocate(s, "array", store.label + " iterator", { length, live, enumeration: { method, domain: "map" } })
}

export const collectionIterator = (m: FloatModel, s: FlowState, recv: Value, method: string): Value | undefined => {
  if (recv.kind !== "ref" || (method !== "entries" && method !== "values" && method !== "keys")) return
  const store = s.heap.get(recv.id)
  if (!store || store.kind === "record") return
  if (store.kind === "map") return iteratedMap(m, s, recv.id, store, method)
  const length = lengthsOf(recv, s)
  if (!length) return
  return m.allocate(s, "array", store.label + " iterator", { length, enumeration: { method, domain: "array", source: recv } })
}

export const loopSource = (m: FloatModel, s: FlowState, source: Value, keys: boolean, label: string): Value => {
  if (keys) return enumerateObject(m, s, source, "keys", label)
  if (source.kind === "iterator") return source.snapshot ?? m.allocate(s, "array", label, { length: source.length, sample: source.sample })
  if (source.kind === "ref") {
    const o = s.heap.get(source.id)
    if (o?.kind === "map") return iteratedMap(m, s, source.id, o, o.isSet ? "values" : "entries")
  }
  if (source.kind !== "string") return source
  if (source.text !== undefined && source.text.length <= 256) return tuple(m, s, label, [...source.text].map(textValue))
  // JS string iteration consumes one code point, not one UTF-16 code unit.
  const count = m.fresh(label + " code point count", "Float64", false)
  s.domains.push(all([term("integer", count), term("ge", count, ZERO), term("le", count, source.length), term("ge", term("plus", count, count), source.length)]))
  return m.allocate(s, "array", label, { length: count, enumeration: { method: "values", domain: "string" } })
}

export const effectiveLength = (s: FlowState, src: Value): Term | undefined => {
  const obj = src.kind === "ref" ? s.heap.get(src.id) : undefined
  if (obj?.enumeration?.domain === "array" && obj.enumeration.source) return lengthsOf(obj.enumeration.source, s)
  if (obj?.live && s.heap.get(obj.live.id)?.epoch !== obj.live.epoch) s.gaps.add("live Map or Set iteration affected by a store mutation")
  return lengthsOf(src, s)
}

// Own-key snapshots differ from enumerable entries. In particular the
// non-enumerable length property belongs to both arrays and boxed strings.
export const enumerateOwn = (m: FloatModel, s: FlowState, v: Value, method: "ownKeys" | "getOwnPropertyNames" | "getOwnPropertySymbols", name: string): Value => {
  const entries = knownFields(m, s, v)
  if (entries) {
    const own = [...entries.keys()]
    if (v.kind === "ref") {
      const cls = s.heap.get(v.id)
      if (cls?.classObject) {
        if (cls.classObject.role === "instance" && cls.classObject.definition.errorInit && method !== "getOwnPropertySymbols")
          s.gaps.add("Error stack descriptors depend on the host")
        const prior = cls.classObject.role === "constructor" ? ["length", "name", "prototype"] : cls.classObject.role === "prototype" ? ["constructor"] : []
        own.splice(0, own.length, ...new Set([...prior, ...(cls.classMembers?.keys() ?? []), ...cls.fields.keys()].filter(publicClassKey)))
      }
    }
    const array = v.kind === "ref" && s.heap.get(v.id)?.kind === "array"
    const keys = own.filter((key): key is string => typeof key === "string").sort(integerKeys)
    const symbols = own.filter((key): key is symbol => typeof key === "symbol")
    if (array || v.kind === "string") {
      const i = keys.findIndex((k) => integerKeys(k, "_") === 0)
      keys.splice(i === -1 ? keys.length : i, 0, "length")
    }
    return tuple(m, s, name, (method === "getOwnPropertySymbols" ? symbols : method === "getOwnPropertyNames" ? keys : [...keys, ...symbols]).map(keyValue))
  }
  const length = m.fresh(name + ".length", "Float64", false)
  s.domains.push(lengthDomain(length))
  return m.allocate(s, "array", name, { length, enumeration: { method: "keys", domain: method === "getOwnPropertyNames" ? "property" : "ownKey" } })
}

// A lost call payload can still have a known iterator contract. Derive the
// contract from the checker at the use site after control-flow narrowing. The
// fresh array admits *all* lengths, including zero. No concrete witness may
// assume a particular implementation of the producing call.
export const typedIterator = async (m: FloatModel, s: FlowState, expr: import("../../lang/ts").Expression, v: Value): Promise<Value> => {
  if (v.kind !== "opaque" || m.runtimeCheck) return v
  const { checker } = m.prog
  const type = await checker.getTypeAtLocation(expr)
  const arrays = async (t: import("../../lang/ts").Type): Promise<boolean> =>
    (await checker.isArrayType(t)) || (await checker.isTupleType(t)) || (t.isIntersection() && (await someAsync(t.types, arrays)))
  const choices = type.isUnion() ? type.types : [type]
  const label = expr.getText()
  if (await everyAsync(choices, arrays)) {
    const length = m.fresh(label + ".length", "Float64", false)
    const element = await checker.getIndexTypeOfType(type, m.ts.IndexKind.Number)
    s.domains.push(lengthDomain(length))
    s.concrete = false
    return m.allocate(s, "array", label, { length, external: true, type, ...(element ? { element } : {}) })
  }
  if (choices.every((t) => (t.flags & m.ts.TypeFlags.StringLike) !== 0)) {
    const text = await m.fromType(s, type, label, false)
    s.concrete = false
    return text
  }
  return v
}
