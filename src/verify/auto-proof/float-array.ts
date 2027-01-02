// Functional array stores. A slice sees the version of its source at copy
// time. A mutable alias sees the new version. No element data is lost when
// an array changes length, and a hole does not poison adjacent elements.
import { flatMapAsync } from "../../lang/ts/async"
import { enumeratedSlot, effectiveLength } from "./float-enumeration"
import { slotCases } from "./float-slots"
import type { StoredObject } from "./float-heap-store"
import {
  type ExprFlow,
  bool,
  equalValues,
  num,
  nullish,
  toNumber,
  selectValue,
  textValue,
  UNDEF,
  value,
  type FloatModel,
  type FlowState,
  type ObjectState,
  type Value,
} from "./float-model"
import { all, any, choose, constOf, FALSE, keyOfTerm, literal, not, ONE, term, TRUE, validIndex, ZERO, type Term } from "./float-terms"
export { keyOfTerm } from "./float-terms"
const closedStoreLimit = 128

export type View = { readonly source: Value } & (
  | { readonly kind: "insert"; readonly start: Term; readonly count: Term; readonly removed: Term; readonly sequence: Value }
  | { readonly kind: "concat"; readonly cut: Term; readonly right: Value }
  | { readonly kind: "typed-copy"; readonly target: string }
  | { readonly kind: "subarray"; readonly start: Term }
  | { readonly kind: "slice"; readonly start: Term }
  | { readonly kind: "edit"; readonly start: Term; readonly removed: Term; readonly items: readonly Value[] }
  | { readonly kind: "fill"; readonly start: Term; readonly end: Term; readonly item: Value }
  | { readonly kind: "reverse"; readonly size: Term; readonly start?: Term }
  | { readonly kind: "write"; readonly index: Term; readonly item: Value; readonly accepted: Term }
)

export const snapshotArray = (m: FloatModel, s: FlowState, o: StoredObject): Value => {
  const copy = { ...o, archived: true, fields: new Map(o.fields), entries: new Map(o.entries), indexes: [...o.indexes] }
  if (o.view?.kind === "subarray") {
    // A constructor or slice copies the current elements. It must not
    // retain the live backing store through this view.
    const root = o.view.source.kind === "ref" && s.heap.get(o.view.source.id)
    if (!root || root.view?.kind === "subarray") {
      s.gaps.add("missing typed view backing store")
      return m.unknown("typed view snapshot")
    }
    copy.view = { kind: "slice", source: snapshotArray(m, s, root), start: o.view.start }
  }
  return m.allocate(s, "array", o.label, copy)
}

export const typedRange = (m: FloatModel, s: FlowState, label: string, recv: Value, o: StoredObject, start: Term, length: Term, live: boolean): Value | undefined => {
  if (!o.typedArrayKind || o.typedArrayKind.startsWith("Big") || !o.typedArrayLimit || o.fields.has("constructor") || o.getters || o.openFields || o.computed) return
  // A supplied call can allocate an ordinary fixed-size typed array.
  // External, resizable and detached buffers need a buffer lifetime model.
  const parent = o.view?.kind === "subarray" ? o.view : undefined
  const view: View = live
    ? { kind: "subarray", source: parent?.source ?? recv, start: parent ? term("plus", parent.start, start) : start }
    : { kind: "slice", source: snapshotArray(m, s, o), start }
  return m.allocate(s, "array", label, { length, dense: TRUE, typedArrayKind: o.typedArrayKind, typedArrayLimit: o.typedArrayLimit, view })
}

export const revise = (o: ObjectState, view: View, length: Term, dense: Term = o.dense): void => {
  o.fields.clear()
  o.indexes.length = 0
  o.length = length
  o.view = view
  o.dense = dense
  o.epoch++
  o.written = true
}

export const projectedArray = (m: FloatModel, s: FlowState, label: string, o: StoredObject, start: Term, length: Term): Value =>
  m.allocate(s, "array", label, { length, dense: o.dense, view: { kind: "slice", start, source: snapshotArray(m, s, o) } })

const select = (m: FloatModel, c: Term, a: Value, b: Value): Value => {
  const exact = selectValue(c, a, b)
  if (exact !== undefined) return exact
  // Even a heterogeneous read preserves both null tags.
  return value(m.unknown("heterogeneous elements"), choose(c, a.nil, b.nil), choose(c, a.undef, b.undef))
}

const viewAt = async (m: FloatModel, s: FlowState, view: View, index: Term, depth: number): Promise<Value> => {
  const original = async (i: Term) => await readIndexed(m, s, view.source, i, depth + 1)
  if (view.kind === "insert") {
    const offset = term("minus", index, view.start)
    const before = term("lt", index, view.start)
    if (constOf(before) === true) return await original(index)
    const match = validIndex(offset, view.count)
    const after = choose(before, index, term("plus", term("minus", index, view.count), view.removed))
    if (constOf(match) === false) return await original(after)
    const inserted = await readIndexed(m, s, view.sequence, offset, depth + 1)
    return constOf(match) === true ? inserted : select(m, match, inserted, await original(after))
  }
  if (view.kind === "concat") {
    const first = term("lt", index, view.cut)
    if (constOf(first) === true) return await original(index)
    const right = await readIndexed(m, s, view.right, term("minus", index, view.cut), depth + 1)
    return constOf(first) === false ? right : select(m, first, await original(index), right)
  }
  if (view.kind === "typed-copy") {
    // The copy covers its complete numeric range. Select only actual
    // converted entries there. The enclosing readIndexed still returns
    // undefined for an absent or fractional index.
    const table = view.source.kind === "ref" ? s.heap.get(view.source.id) : undefined
    const size = constOf(table?.length)
    if (
      constOf(index) === undefined &&
      table?.archived &&
      !table.external &&
      !table.view &&
      !table.epoch &&
      !table.openFields &&
      typeof size === "number" &&
      size > 0 &&
      size <= closedStoreLimit &&
      size <= table.fields.size
    ) {
      let datum: Value | undefined
      for (let i = 0; i < size; i++) {
        const source = table.fields.get(String(i))
        if (!source || source.kind !== "number" || typeof constOf(source.scalar) !== "number" || constOf(nullish(source)) !== false)
          return convertElement(m, view.target, await original(index))
        const n = convertElement(m, view.target, source)
        datum = datum ? select(m, term("eq", index, literal(i)), n, datum) : n
      }
      if (datum) return datum
    }
    return convertElement(m, view.target, await original(index))
  }
  if (view.kind === "slice" || view.kind === "subarray") return await original(term("plus", view.start, index))
  if (view.kind === "reverse") {
    const offset = view.start ? term("minus", index, view.start) : index
    const reversed = term("minus", term("minus", view.size, ONE), offset)
    return await original(view.start ? choose(validIndex(offset, view.size), term("plus", view.start, reversed), index) : reversed)
  }
  if (view.kind === "write") {
    const hit = all([view.accepted, term("eq", view.index, index)])
    return constOf(hit) === true ? view.item : select(m, hit, view.item, await original(index))
  }
  if (view.kind === "fill") {
    const hit = all([term("ge", index, view.start), term("lt", index, view.end)])
    return constOf(hit) === true ? view.item : select(m, hit, view.item, await original(index))
  }
  const relative = term("minus", index, view.start)
  const at = constOf(relative)
  if (typeof at === "number" && view.items[at] !== undefined) return view.items[at]!
  const translated = choose(term("lt", index, view.start), index, term("plus", term("minus", index, literal(view.items.length)), view.removed))
  let item = await original(translated)
  for (const [i, v] of view.items.entries()) item = select(m, term("eq", relative, literal(i)), v, item)
  return item
}

export const convertElement = (m: FloatModel, name: string | undefined, input: Value): Value => {
  if (!name) return input
  const n = toNumber(input)
  if (n !== undefined) {
    if (name === "Float64Array") return num(n)
    const conversion = {
      Int8Array: "int8",
      Uint8Array: "uint8",
      Uint8ClampedArray: "clamp8",
      Int16Array: "int16",
      Uint16Array: "uint16",
      Int32Array: "int32",
      Uint32Array: "uint32",
      Float32Array: "float32",
    } as const
    const op = conversion[name as keyof typeof conversion]
    if (op) return num(term(op, n))
  }
  return value(m.unknown("typed array conversion"), FALSE, FALSE)
}

const integerElements: Record<string, readonly [number, number]> = {
  Uint8Array: [0, 255],
  Uint8ClampedArray: [0, 255],
  Int8Array: [-128, 127],
  Uint16Array: [0, 65535],
  Int16Array: [-32768, 32767],
  Uint32Array: [0, 4294967295],
  Int32Array: [-2147483648, 2147483647],
}
const elementAt = async (m: FloatModel, s: FlowState, id: number, o: StoredObject, index: Term): Promise<Value> => {
  if (o.enumeration) return await enumeratedSlot(m, s, o.enumeration, index)
  const exact = constOf(index)
  const key = typeof exact === "number" ? String(exact) : undefined
  if (key !== undefined && o.fields.has(key)) return o.fields.get(key)!
  if (o.epoch === 0 && o.slots && typeof exact === "number" && exact < o.slots.end) return UNDEF
  // An array can have named properties at every epoch. Only a closed
  // initial store can use its numeric fields as an exhaustive enumeration.
  const size = constOf(o.length)
  if (
    o.epoch === 0 &&
    !o.external &&
    !o.openFields &&
    o.element === undefined &&
    typeof size === "number" &&
    size > 0 &&
    size <= closedStoreLimit &&
    size <= o.fields.size &&
    Array.from({ length: size }, (_, i) => String(i)).every((k) => o.fields.has(k))
  ) {
    let selected = (o.epoch === 0 ? o.sample : undefined) ?? UNDEF
    for (const [k, item] of o.fields) {
      if (typeof k !== "string" || !/^(?:0|[1-9]\d*)$/.test(k)) continue
      selected = select(m, term("eq", index, literal(Number(k))), item, selected)
    }
    return selected
  }
  if (o.sample !== undefined && o.epoch === 0) {
    if (o.sample.kind !== "opaque") return o.sample
    // Each unrolled suffix element is a separate unknown. Reuse only
    // the identical index. A prior read does not close the store.
    const hit = o.indexes.find((r) => r.index === index)
    if (hit) return hit.datum
    const fresh = m.unknown(o.sample.reason)
    const item = value(fresh, o.sample.nil.kind === "literal" ? o.sample.nil : fresh.nil, o.sample.undef.kind === "literal" ? o.sample.undef : fresh.undef)
    s.heap.edit(id).indexes.push({ index, datum: item })
    return item
  }
  const declared = o.epoch === 0 && typeof exact === "number" ? (o.tuple?.[exact] ?? o.element) : o.element
  if (declared !== undefined) {
    const previous = o.indexes.find((r) => r.index === index)
    if (previous) return previous.datum
    const domain = o.typedArrayKind ? integerElements[o.typedArrayKind] : undefined
    const canReplay =
      o.input && o.epoch === 0 && (o.typedArrayKind === undefined || o.typedArrayKind === "Float64Array" || o.typedArrayKind === "Float32Array" || domain !== undefined)
    const label = o.label + "[" + (key ?? "index") + "]"
    const item =
      domain || o.typedArrayKind === "Float32Array" || o.typedArrayKind === "Float64Array"
        ? num(m.fresh(label, "Float64", canReplay))
        : await m.fromType(s, declared, label, canReplay)
    if (domain && item.kind === "number") {
      const n = item.scalar
      s.domains.push(all([term("integer", n), term("ge", n, literal(domain[0])), term("le", n, literal(domain[1])), not(term("same", n, literal(-0)))]))
    }
    if (item.kind === "number" && o.typedArrayKind === "Float32Array") s.domains.push(term("same", item.scalar, term("float32", item.scalar)))
    if (item.kind !== "ref")
      for (const prior of o.indexes) {
        const same = equalValues(item, prior.datum, "same")
        if (same !== undefined) s.domains.push(any([not(term("eq", index, prior.index)), ...(o.length !== undefined ? [not(validIndex(index, o.length))] : []), same]))
      }
    const local = s.heap.edit(id)
    local.indexes.push({ index, datum: item })
    if (key !== undefined) local.fields.set(key, item)
    return item
  }
  const seen = o.indexes.find((slot) => slot.index === index)
  if (seen) return seen.datum
  const item = m.unknown("array element value")
  const local = s.heap.edit(id)
  local.indexes.push({ index, datum: item })
  return item
}

export const readIndexed = async (m: FloatModel, s: FlowState, recv: Value, index: Term, depth = 0): Promise<Value> => {
  const len = effectiveLength(s, recv)
  if (len === undefined || depth > 128) return m.unknown(depth > 128 ? "array version budget" : "collection length")
  const valid = validIndex(index, len)
  if (constOf(valid) === false) return UNDEF
  if (recv.kind === "string") {
    const i = constOf(index)
    const ch = typeof i === "number" && recv.text !== undefined ? recv.text[i] : undefined
    const result = ch !== undefined ? textValue(ch) : value({ kind: "string", length: ONE, key: "character:" + recv.key + ":" + keyOfTerm(index) })
    return value(result, FALSE, not(valid))
  }
  if (recv.kind !== "ref") return m.unknown("indexed receiver")
  const o = s.heap.get(recv.id)
  if (!o) return m.unknown("indexed receiver")
  const result = o.view ? await viewAt(m, s, o.view, index, depth) : await elementAt(m, s, recv.id, o, index)
  // Entries of an array literal already include UNDEF for elisions.
  // A widened store can be sparse without specifying which slots are holes.
  // A standard typed array has an element for every valid index. Use the
  // current modeled length above, including zero for a detached view.
  // Neither this rule nor a write assumes a previous length still holds.
  const defined =
    o.slots && !o.view && o.epoch === 0
      ? hasIndex(m, s, recv, index)
      : o.typedArrayKind || o.view || o.epoch === 0
        ? TRUE
        : any([o.dense, m.fresh(o.label + " element is present", "Bool", false)])
  const present = all([valid, defined])
  return value(result, all([present, result.nil]), any([not(present), result.undef]))
}

// The iterator, find and includes read holes as undefined. Other array
// callback algorithms and indexOf perform HasProperty before the read.
export const hasIndex = (m: FloatModel, s: FlowState, recv: Value, index: Term, depth = 0): Term => {
  const o = recv.kind === "ref" ? s.heap.get(recv.id) : undefined
  if (!o?.length || depth > 128) return m.fresh("slot exists", "Bool", false)
  const valid = validIndex(index, o.length)
  if (constOf(valid) === false || o.typedArrayKind || constOf(o.dense) === true) return valid
  const v = o.view
  if (!v) {
    if (o.epoch !== 0) return all([valid, any([o.dense, m.fresh("slot exists", "Bool", false)])])
    if (o.slots) {
      const i = constOf(index)
      if (typeof i === "number" && i < o.slots.end) return all([valid, literal(o.slots.present.has(i))])
      const hit = any([...o.slots.present].map((k) => term("eq", index, literal(k))))
      return all([valid, choose(term("lt", index, literal(o.slots.end)), hit, m.fresh("array slot exists", "Bool", false))])
    }
    if (o.holes) return all([valid, ...o.holes.map((h) => not(term("eq", index, literal(h))))])
    return all([valid, o.dense])
  }
  const prev = (i: Term) => hasIndex(m, s, v.source, i, depth + 1)
  if (v.kind === "typed-copy" || v.kind === "subarray") return valid
  if (v.kind === "write") return all([valid, any([all([v.accepted, term("eq", index, v.index)]), prev(index)])])
  if (v.kind === "insert") {
    const inside = validIndex(term("minus", index, v.start), v.count)
    const prior = choose(term("lt", index, v.start), index, term("plus", term("minus", index, v.count), v.removed))
    return all([valid, any([inside, prev(prior)])])
  }
  if (v.kind === "concat") return all([valid, choose(term("lt", index, v.cut), prev(index), hasIndex(m, s, v.right, term("minus", index, v.cut), depth + 1))])
  if (v.kind === "slice") return all([valid, prev(term("plus", v.start, index))])
  if (v.kind === "reverse") return all([valid, prev(term("minus", term("minus", v.size, ONE), index))])
  if (v.kind === "fill") return all([valid, any([all([term("ge", index, v.start), term("lt", index, v.end)]), prev(index)])])
  const i = term("minus", index, v.start)
  const selected = choose(term("lt", index, v.start), index, term("plus", term("minus", index, literal(v.items.length)), v.removed))
  return all([valid, any([validIndex(i, literal(v.items.length)), prev(selected)])])
}

export const arraySearch = async (m: FloatModel, s: FlowState, recv: Value, method: string, len: Term, args: readonly Value[], label: string): Promise<ExprFlow[] | undefined> => {
  const reverse = method === "lastIndexOf",
    includes = method === "includes"
  const needle = args[0] ?? UNDEF
  const supplied = args[1] === undefined ? undefined : toNumber(args[1])
  if (args[1] !== undefined && !supplied) return
  const end = term("minus", len, ONE)
  const j = supplied ? choose(term("nan", supplied), ZERO, term("trunc", supplied)) : reverse ? end : ZERO
  const start = choose(term("lt", j, ZERO), reverse ? term("plus", len, j) : term("max", ZERO, term("plus", len, j)), reverse ? term("min", j, end) : j)
  const size = constOf(len)
  const limit = typeof size === "number" ? Math.min(64, size) : 2
  const at = (i: number) => term(reverse ? "minus" : "plus", start, literal(i))
  // Unknown suffix models may prove bounds. They are not input variables
  // and cannot be used in a concrete error unless the prefix decides it.
  const unobserved = m.fresh(label + " suffix", "Float64", false)
  const next = at(limit)
  const stillValid = all([validIndex(next, len), validIndex(unobserved, len), term(reverse ? "le" : "ge", unobserved, next)])
  const collection = recv.kind === "ref" ? s.heap.get(recv.id) : undefined
  // A newly allocated local object cannot already be in a pristine input.
  const absent =
    needle.kind === "ref" &&
    constOf(nullish(needle)) === false &&
    !s.heap.get(needle.id)?.external &&
    !s.heap.get(needle.id)?.type &&
    collection?.input === true &&
    collection.epoch === 0 &&
    !collection.view &&
    !collection.written
  if (absent) return [{ state: s, value: includes ? bool(false) : num(-1) }]
  let choices = [{ state: s, result: choose(stillValid, unobserved, literal(-1)) }]
  for (let k = limit - 1; k >= 0; k--) {
    const i = at(k)
    choices = await flatMapAsync(choices, async ({ state, result }) =>
      (await slotCases(m, state, async () => await readIndexed(m, state, recv, i))).map(({ state: next, value: item }) => {
        const match = equalValues(needle, item, includes ? "map" : "strict") ?? m.fresh(label + " equality", "Bool", false)
        const hit = all([includes ? validIndex(i, len) : hasIndex(m, next, recv, i), match])
        return { state: next, result: choose(hit, i, result) }
      })
    )
    if (choices.length > 64) {
      choices = choices.slice(0, 64)
      for (const c of choices) c.state.gaps.add("array search alias partition budget exhausted")
    }
  }
  return choices.map(({ state, result }) => ({ state, value: includes ? bool(term("ge", result, ZERO)) : num(result) }))
}
