// Collection models use reference identity, current length, and per-key map presence/value.
import { cardinality, constrainEntries, containsKey, updateCount } from "./float-cardinality"
import { replaceLiteral } from "./float-string-code"
import { convertElement, readIndexed, keyOfTerm, projectedArray, snapshotArray, revise, typedRange } from "./float-array"
export { readIndexed } from "./float-array"
import type { TsExpression } from "../ast-utils"
import { mayReadPosition, OPEN_LENGTH, openSlice } from "./float-open-sites"
import { demand, observe, tagRead, type Lookup } from "./float-demand"
import type { StoredObject } from "./float-heap-store"
import { keyValue, symbolReadOnly, symbolReceiver, type JsPropertyKey } from "./float-symbols"
import {
  bool,
  concreteValue,
  equalValues,
  lengthsOf,
  nullish,
  num,
  selectValue,
  textValue,
  toNumber,
  UNDEF,
  value,
  type FloatModel,
  type FlowState,
  type Frame,
  type ObjectState,
  type Value,
} from "./float-model"
import { all, any, choose, constOf, FALSE, knownGuard, literal, not, ONE, term, TRUE, validIndex, validLength, ZERO, type Term } from "./float-terms"

const keyOf = (v: Value): JsPropertyKey | undefined => {
  if (constOf(v.nil) === true) return "null"
  if (constOf(v.undef) === true) return "undefined"
  if (constOf(nullish(v)) !== false) {
    const payload = keyOf(value(v, FALSE, FALSE))
    if (typeof payload !== "string") return undefined
    // Optional keys are real Map keys. Their null tags participate in
    // SameValueZero just like their non-null payload.
    return "nullable:" + JSON.stringify([payload, keyOfTerm(v.nil), keyOfTerm(v.undef)])
  }
  if (v.kind === "symbol") return v.key
  if (v.kind === "string") return v.key
  if (v.kind === "ref") return `ref:${v.id}`
  if ((v.kind === "number" || v.kind === "bool") && constOf(nullish(v)) === false) return keyOfTerm(v.scalar)
  return undefined
}
const labelOf = (s: FlowState, v: Value): string | undefined => (v.kind === "ref" ? s.heap.get(v.id)?.label : v.kind === "string" ? (v.text ?? v.key) : undefined)

export const readElement = async (m: FloatModel, s: FlowState, node: import("../../lang/ts").ElementAccessExpression, recv: Value, ix: Value, frame?: Frame): Promise<Value> => {
  demand(s, ix)
  const len = lengthsOf(recv, s)
  if (len === undefined) {
    const key = ix.kind === "string" ? ix.text : undefined
    if (recv.kind === "ref" && key !== undefined) {
      const object = s.heap.get(recv.id)
      if (object !== undefined) return await m.getField(s, recv.id, key)
    }
    if (recv.kind !== "opaque" || !(await mayReadPosition(m, node, ix))) return m.unknown(`indexed read ${node.getText()}`)
  }
  // Property keys are strings. In particular, null, undefined, false and "01" are
  // not equivalent to the numeric indices that Number(...) would produce.
  const text = ix.kind === "string" ? ix.text : undefined
  const n = ix.kind === "number" ? ix.scalar : text !== undefined && /^(?:0|[1-9]\d*)$/.test(text) ? literal(Number(text)) : undefined
  const index = n !== undefined ? choose(nullish(ix), literal(NaN), n) : undefined
  const lookup: Lookup = { observed: false, uses: [] }
  const t = labelOf(s, recv) ?? node.expression.getText()
  m.offer(
    s,
    {
      node,
      code: "ts/bounds-out-of-range",
      lookup,
      ...(len === undefined
        ? { why: OPEN_LENGTH }
        : index === undefined
          ? { why: "index property-key conversion is unmodelled" }
          : { bad: not(validIndex(index, len)), witness: { index, [`${t}.length`]: len } }),
      property: `0 <= ${node.argumentExpression.getText()} < ${t}.length and the index is integral`,
      message: `Index \`${node.argumentExpression.getText()}\` can be fractional or outside \`${t}\` in \`${node.getText()}\`.`,
      remediation: "Require Number.isInteger(index) and 0 <= index < length before indexing.",
    },
    frame
  )
  return tagRead(index !== undefined ? await readIndexed(m, s, recv, index) : m.unknown("non-numeric property key"), lookup)
}

export const assertNonNull = (m: FloatModel, s: FlowState, node: TsExpression, v: Value, frame?: Frame): void => {
  m.offer(
    s,
    {
      node,
      code: "ts/unsafe-non-null-assertion",
      bad: nullish(v),
      property: `${node.getText()} is non-nullish`,
      message: `Non-null assertion \`${node.getText()}\` can erase a null or undefined value.`,
      remediation: "Narrow the evaluated value against both null and undefined before using it.",
      witness: { "value is null": v.nil, "value is undefined": v.undef },
    },
    frame
  )
}

export const clip = (n: Term, lo: Term, hi: Term): Term => term("min", hi, term("max", lo, n))
export const truncated = (n: Term): Term => choose(term("nan", n), ZERO, term("trunc", n))
export const relative = (n: Term, length: Term): Term => {
  const i = truncated(n)
  return choose(term("lt", i, ZERO), term("max", ZERO, term("plus", length, i)), term("min", length, i))
}

export const mutationCanContinue = (s: FlowState, recv: Value, name: string, args: readonly Value[]): Term | undefined => {
  const o = recv.kind === "ref" ? s.heap.get(recv.id) : undefined
  if (o?.frozen && /^(?:push|pop|shift|unshift|splice|sort|reverse|fill|copyWithin)$/.test(name)) return FALSE
  if (o?.kind !== "array" || o.length === undefined) return undefined
  if (o.typedArrayLimit !== undefined && /^(?:push|pop|shift|unshift|splice)$/.test(name)) return FALSE
  if (name === "push" || name === "unshift") return validLength(term("plus", o.length, literal(args.length)))
  if (name === "splice") {
    const start = args[0] === undefined ? ZERO : toNumber(args[0])
    const count = args[1] === undefined ? undefined : toNumber(args[1])
    if (start === undefined || (args.length > 1 && count === undefined)) return undefined
    const remaining = term("minus", o.length, relative(start, o.length))
    const removed = args.length === 0 ? ZERO : count === undefined ? remaining : clip(truncated(count), ZERO, remaining)
    return validLength(term("plus", term("minus", o.length, removed), literal(Math.max(0, args.length - 2))))
  }
  return undefined
}

const mapEntry = async (m: FloatModel, s: FlowState, o: ObjectState, key: Value): Promise<{ present: Term; item: Value } | undefined> => {
  const token = keyOf(key)
  if (token === undefined) return undefined
  const found = o.entries.get(token)
  if (found !== undefined) return { present: found.present, item: found.value }
  let present = o.mapCleared ? FALSE : m.fresh(`${o.label}.has(${String(token)})`, "Bool", o.input)
  let item = o.element === undefined ? m.unknown(`${o.label} value`) : await m.fromType(s, o.element, `${o.label}.get(${String(token)})`, o.input)
  for (const e of o.entries.values()) {
    let eq = equalValues(key, e.key, "map")
    if (eq === undefined) {
      // Equality of separate symbolic strings can hold only for equal lengths.
      // Treat aliasing as an abstraction if the complete relation is unavailable.
      if (key.kind !== "string" || e.key.kind !== "string") return undefined
      eq = all([term("eq", key.length, e.key.length), m.fresh("map key strings compare equal", "Bool", false)])
    }
    if (constOf(eq) === false) continue
    const merged = selectValue(eq, e.value, item)
    if (merged === undefined) return undefined
    present = choose(eq, e.present, present)
    item = merged
  }
  o.entries.set(token, { key, present, value: item })
  constrainEntries(s, o)
  return { present, item }
}

const mutateMap = (o: ObjectState, key: Value, present: Term, item: Value): void => {
  const token = keyOf(key)
  if (token === undefined) {
    o.entries.clear()
    o.mapCleared = false
    o.mapOrderKnown = false
    o.epoch++
    return
  }
  // Map and Set canonicalize a present numeric -0 key to +0. A Map's
  // value preserves its sign even when the key is zero.
  const storedKey =
    key.kind === "number" && constOf(nullish(key)) === false ? value({ ...key, scalar: choose(term("zero", key.scalar), ZERO, key.scalar) }, key.nil, key.undef) : key
  const storedItem = o.isSet && constOf(present) === true ? storedKey : item
  for (const [k, entry] of o.entries) {
    if (k === token) continue
    const eq = equalValues(key, entry.key, "map")
    if (constOf(eq) === false) continue
    if (constOf(entry.present) !== false) o.mapOrderKnown = false
    if (eq === undefined) {
      o.entries.delete(k)
      o.mapCleared = false
      o.epoch++
      continue
    }
    const v = selectValue(eq, storedItem, entry.value)
    if (v === undefined) {
      o.entries.delete(k)
      o.mapCleared = false
      o.epoch++
    } else o.entries.set(k, { key: entry.key, present: choose(eq, present, entry.present), value: v })
  }
  // A lookup can cache an absent key, and delete keeps a tombstone for
  // later lookups. Neither occupies an insertion position in the Map.
  if (constOf(present) === true && constOf(o.entries.get(token)?.present) === false) o.entries.delete(token)
  o.entries.set(token, { key: storedKey, present, value: storedItem })
}

// Group iteration discovers an existing entry. It cannot grow the group count.
export const observeGroup = (s: FlowState, o: ObjectState, key: Value, item: Value) => {
  mutateMap(o, key, TRUE, item)
  constrainEntries(s, o)
}

export const seedMapEntry = async (m: FloatModel, s: FlowState, o: ObjectState, key: Value, item: Value): Promise<void> => {
  const previous = o.mapCleared ? containsKey(m, o, key) : (await mapEntry(m, s, o, key))?.present
  updateCount(m, s, o, previous, true)
  mutateMap(o, key, TRUE, item)
}

const mapCall = async (m: FloatModel, s: FlowState, o: ObjectState, v: Value, method: string, args: readonly Value[]): Promise<Value | undefined> => {
  if (method === "clear" || method === "set" || method === "delete" || (method === "add" && o.isSet)) {
    if (method !== "clear") cardinality(m, s, o)
    o.written = true
    o.epoch++
  }
  if (method === "clear") {
    o.entries.clear()
    o.cardinality = ZERO
    o.mapCleared = true
    o.mapOrderKnown = true
    return UNDEF
  }
  const raw = args[0] ?? UNDEF
  const key = constOf(nullish(raw)) === undefined && knownGuard(s.facts, raw.nil) === false && knownGuard(s.facts, raw.undef) === false ? value(raw, FALSE, FALSE) : raw
  if (method === "add" && o.isSet) {
    await seedMapEntry(m, s, o, key, key)
    return v
  }
  if (method === "set") {
    await seedMapEntry(m, s, o, key, args[1] ?? UNDEF)
    return v
  }
  if (method !== "get" && method !== "has" && method !== "delete") return undefined
  const e = await mapEntry(m, s, o, key)
  if (method === "delete") {
    updateCount(m, s, o, e?.present ?? (o.mapCleared ? containsKey(m, o, key) : undefined), false)
    mutateMap(o, key, FALSE, UNDEF)
  }
  if (e === undefined) return m.unknown(`${o.label}.${method} key`)
  if (method !== "get") return bool(e.present)
  return value(e.item, all([e.present, e.item.nil]), any([not(e.present), e.item.undef]))
}

// A write to a typed array of optional values preserves absence. Keep the
// lookup on the stored value so a subsequent consumer still has to prove it.
const storeElement = async (m: FloatModel, s: FlowState, target: StoredObject, v: Value) => {
  if (!v.reads) return
  if (target.element && (await m.prog.checker.isTypeAssignableTo(await m.prog.checker.getUndefinedType(), target.element))) observe(v)
  else demand(s, v)
}

export const collectionCall = async (
  m: FloatModel,
  s: FlowState,
  node: import("../../lang/ts").CallExpression,
  recv: Value,
  method: string,
  args: readonly Value[],
  frame?: Frame
): Promise<Value | undefined> => {
  const o = recv.kind === "ref" ? s.heap.get(recv.id) : undefined
  if (recv.kind === "ref" && o?.kind === "map") return await mapCall(m, s, s.heap.edit(recv.id), recv, method, args)
  const len = lengthsOf(recv, s)
  if (len === undefined) return void (await openSlice(m, s, node, recv, method, args, OPEN_LENGTH, frame))
  if (method === "at") {
    const n = args[0] !== undefined ? toNumber(args[0]) : ZERO
    if (n === undefined) return undefined
    const i = truncated(n)
    const idx = choose(term("lt", i, ZERO), term("plus", len, i), i)
    return await readIndexed(m, s, recv, idx)
  }
  if (recv.kind === "string" && recv.text !== undefined && (method === "replace" || method === "replaceAll")) return replaceLiteral(m, node, recv.text, method, args)
  if (recv.kind === "string" && recv.text !== undefined && (method === "indexOf" || method === "lastIndexOf" || method === "split")) {
    const needle = args[0] ?? UNDEF
    const position = args[1] ?? UNDEF
    const part = concreteValue(needle)
    const omitted = constOf(position.undef) === true
    const offset = omitted ? undefined : constOf(toNumber(position))
    if ((part !== undefined || constOf(needle.undef) === true) && ((omitted && offset === undefined) || typeof offset === "number")) {
      if (method === "split") {
        // split("") produces individual UTF-16 code units, unlike string
        // iteration. Missing separator and empty separator are distinct.
        const fields = part === undefined ? (offset !== undefined && offset >>> 0 === 0 ? [] : [recv.text]) : recv.text.split(String(part), offset)
        return m.allocate(s, "array", node.getText(), { length: literal(fields.length), dense: TRUE, fields: new Map(fields.map((f, i) => [String(i), textValue(f)])) })
      }
      return num(recv.text[method](String(part), offset))
    }
  }
  const live = method === "subarray" && m.replayingInput && !!o?.typedArrayKind && !o.external && !o.input
  if (live || method === "slice" || ((method === "substring" || method === "substr") && recv.kind === "string")) {
    const a = args[0] === undefined ? ZERO : toNumber(args[0])
    const b = args[1] === undefined ? len : toNumber(args[1])
    if (a === undefined || b === undefined) return void (await openSlice(m, s, node, recv, method, args, "slice endpoint coercion is unmodelled", frame))
    const sub = method === "substring"
    const start = sub ? clip(truncated(a), ZERO, len) : relative(a, len)
    if (method === "substr" && recv.kind === "string") {
      // Annex B substr takes a length, not an end offset. Compute the
      // available suffix first to avoid rounding a large start + length.
      const available = term("minus", len, start)
      const size = args[1] === undefined ? available : choose(args[1].undef, available, clip(truncated(b), ZERO, available))
      const p = constOf(start),
        n = constOf(size)
      if (recv.text !== undefined && typeof p === "number" && typeof n === "number") return textValue(recv.text.slice(p, p + n))
      return value({ kind: "string", length: size, key: `substr:${recv.key}:${keyOfTerm(start)}:${keyOfTerm(size)}` })
    }
    const end = args[1] === undefined ? len : choose(args[1].undef, len, sub ? clip(truncated(b), ZERO, len) : relative(b, len))
    const difference = term("minus", end, start)
    const size = sub ? term("abs", difference) : term("max", ZERO, difference)
    if (args.length > 1 && !sub && !live) {
      m.offer(
        s,
        {
          node,
          code: "ts/bounds-out-of-range",
          bad: all([term("ge", a, ZERO), term("ge", b, ZERO), term("gt", start, end)]),
          property: "slice endpoints are ordered",
          message: `Slice \`${node.getText()}\` can have its end before its start.`,
          remediation: "Check the order of the start and end coordinates.",
          witness: { start, end },
        },
        frame
      )
    }
    if (recv.kind === "string") {
      const ac = constOf(a),
        bc = args[1] !== undefined && constOf(args[1].undef) === true ? undefined : constOf(b)
      const text =
        recv.text !== undefined && typeof ac === "number" && (args[1] === undefined || constOf(args[1].undef) === true || typeof bc === "number")
          ? sub
            ? recv.text.substring(ac, bc as number | undefined)
            : recv.text.slice(ac, bc as number | undefined)
          : undefined
      return value({ kind: "string", length: size, key: `slice:${recv.key}:${keyOfTerm(start)}:${keyOfTerm(end)}`, ...(text !== undefined ? { text } : {}) })
    }
    if (o?.typedArrayKind && m.replayingInput) return typedRange(m, s, node.getText(), recv, o, start, size, live)
    return o === undefined ? undefined : projectedArray(m, s, node.getText(), o, start, size)
  }
  if (["indexOf", "lastIndexOf", "findIndex", "findLastIndex", "search"].includes(method)) {
    const result = m.fresh(node.getText(), "Float64", false)
    s.domains.push(all([term("integer", result), term("ge", result, literal(-1)), term(recv.kind === "string" ? "le" : "lt", result, len)]))
    return num(result)
  }
  if (recv.kind !== "ref" || o?.kind !== "array") return undefined
  if (method === "join") {
    // Primitive coercions are pure. An object separator or element can run
    // arbitrary code, including writes to slots that have yet to be read.
    const n = constOf(len)
    if (typeof n !== "number" || o.external || o.getters || o.openFields || o.computed || o.view || n > o.fields.size + (o.holes?.length ?? 0)) return undefined
    const separator = args[0] ?? UNDEF
    const raw = concreteValue(separator)
    if (raw === undefined && constOf(separator.undef) !== true) return undefined
    const parts: string[] = []
    for (let i = 0; i < n; i++) {
      const item = await readIndexed(m, s, recv, literal(i))
      if (constOf(nullish(item)) === true) {
        parts.push("")
        continue
      }
      const element = concreteValue(item)
      if (element === undefined) return undefined
      parts.push(String(element))
    }
    try {
      return textValue(parts.join(raw === undefined ? "," : String(raw)))
    } catch {
      // The target may throw a RangeError on a string too large to allocate.
      return undefined
    }
  }
  if (method === "push" || method === "unshift" || method === "splice" || method === "fill") {
    const offset = method === "splice" ? 2 : 0
    for (const item of args.slice(offset, method === "fill" ? 1 : undefined)) await storeElement(m, s, o, item)
  }
  if (method === "filter" || method === "map" || method === "flat" || method === "flatMap") {
    const n = method === "map" ? len : m.fresh(`${node.getText()}.length`, "Float64", false)
    s.domains.push(validLength(n))
    if (method === "filter") s.domains.push(term("le", n, len))
    return m.allocate(s, "array", node.getText(), {
      length: n,
      dense: method === "map" ? o.dense : TRUE,
      openFields: true,
      // Only filter preserves the element type. A mapper can change
      // the type, including returning null or undefined.
      ...(method === "filter" && o.element !== undefined ? { element: o.element } : {}),
    })
  }
  if (method === "find" || method === "findLast") {
    const match = m.fresh(`${node.getText()} finds an element`, "Bool", false)
    s.domains.push(term("or", not(match), term("gt", len, ZERO)))
    const ix = m.fresh("matching index", "Float64", false)
    s.domains.push(term("or", not(match), validIndex(ix, len)))
    const got = await readIndexed(m, s, recv, ix)
    return value(got, all([match, got.nil]), any([not(match), got.undef]))
  }
  if (o.frozen) return undefined
  if (method === "reverse") {
    if (o.view?.kind === "subarray") {
      if (o.view.source.kind !== "ref") return
      const root = s.heap.edit(o.view.source.id)
      if (!root.length) return
      revise(root, { kind: "reverse", start: o.view.start, size: len, source: snapshotArray(m, s, root) }, root.length)
      return recv
    }
    revise(s.heap.edit(recv.id), { kind: "reverse", source: snapshotArray(m, s, o), size: len }, len)
    return recv
  }
  if (method === "fill") {
    // The numeric typed-array intrinsic converts its fill value once,
    // even for an empty range. An object conversion can call user code.
    const input = args[0] ?? UNDEF
    if (o.typedArrayKind && (o.typedArrayKind.startsWith("Big") || toNumber(input) === undefined)) return undefined
    const item = convertElement(m, o.typedArrayKind, input)
    const a = args[1] === undefined ? ZERO : toNumber(args[1])
    const b = args[2] === undefined ? len : toNumber(args[2])
    if (!a || !b) return undefined
    const start = relative(a, len)
    const end = args[2] === undefined ? len : choose(args[2].undef, len, relative(b, len))
    if (o.view?.kind === "subarray") {
      const view = o.view
      if (view.source.kind !== "ref") return
      const root = s.heap.edit(view.source.id)
      if (!root.length) return
      revise(root, { kind: "fill", source: snapshotArray(m, s, root), start: term("plus", view.start, start), end: term("plus", view.start, end), item }, root.length)
      return recv
    }
    revise(s.heap.edit(recv.id), { kind: "fill", source: snapshotArray(m, s, o), start, end, item }, len, any([o.dense, all([term("zero", start), term("eq", end, len)])]))
    return recv
  }
  if (!["pop", "shift", "push", "unshift", "splice"].includes(method)) return undefined
  const target = s.heap.edit(recv.id)
  target.written = true
  if (method === "pop" || method === "shift") {
    const idx = method === "pop" ? term("minus", len, ONE) : ZERO
    const datum = await readIndexed(m, s, recv, idx)
    revise(target, { kind: "edit", source: snapshotArray(m, s, target), start: idx, removed: ONE, items: [] }, term("max", ZERO, term("minus", len, ONE)))
    return datum
  }
  if (method === "push" || method === "unshift") {
    const size = term("plus", len, literal(args.length))
    revise(target, { kind: "edit", source: snapshotArray(m, s, target), start: method === "push" ? len : ZERO, removed: ZERO, items: args }, size)
    s.facts.push(validLength(size))
    return num(size)
  }
  if (method === "splice") {
    const start = args[0] === undefined ? ZERO : toNumber(args[0])
    const count = args[1] === undefined ? undefined : toNumber(args[1])
    if (start === undefined || (args.length > 1 && count === undefined)) return undefined
    const remaining = term("minus", len, relative(start, len))
    const removed = args.length === 0 ? ZERO : count === undefined ? remaining : clip(truncated(count), ZERO, remaining)
    const size = term("plus", term("minus", len, removed), literal(Math.max(0, args.length - 2)))
    const offset = relative(start, len)
    const old = snapshotArray(m, s, target)
    revise(target, { kind: "edit", source: old, start: offset, removed, items: args.slice(2) }, size)
    s.facts.push(validLength(size))
    return m.allocate(s, "array", node.getText(), { length: removed, dense: o.dense, view: { kind: "slice", source: old, start: offset } })
  }
  return undefined
}

export const writeIndex = async (m: FloatModel, s: FlowState, o: ObjectState, index: Term, rhs: Value): Promise<Term | undefined> => {
  const len = o.length
  if (o.frozen || len === undefined) return
  if (o.view?.kind === "subarray") {
    const { source, start } = o.view
    if (source.kind !== "ref" || toNumber(rhs) === undefined) return
    const target = choose(validIndex(index, len), term("plus", start, index), literal(-1))
    return await writeIndex(m, s, s.heap.edit(source.id), target, rhs)
  }
  await storeElement(m, s, o, rhs)
  const ordinary = o.typedArrayKind === undefined
  const accepted = validIndex(index, ordinary ? literal(4294967295) : len)
  const size = ordinary ? choose(accepted, term("max", len, term("plus", index, ONE)), len) : len
  const dense = ordinary ? all([o.dense, any([not(accepted), term("le", index, len)])]) : TRUE
  const item = convertElement(m, o.typedArrayKind, rhs)
  revise(o, { kind: "write", index, accepted, item, source: snapshotArray(m, s, o) }, size, dense)
  return TRUE
}

export const setProperty = async (m: FloatModel, s: FlowState, recv: Value, name: JsPropertyKey, rhs: Value): Promise<Term | undefined> => {
  if (recv.kind !== "ref") return
  const stored = s.heap.get(recv.id)
  if (stored === undefined || stored.frozen) return
  if (symbolReceiver(s, recv.id) && symbolReadOnly(name)) return FALSE
  if ((stored.kind === "array" || stored.kind === "map") && (name === Symbol.iterator || name === Symbol.isConcatSpreadable))
    s.gaps.add("mutation of a collection's intrinsic protocol is unmodelled")
  const o = s.heap.edit(recv.id)
  o.written = true
  if (o.kind === "array" && name === "length" && o.length !== undefined) {
    if (o.typedArrayLimit !== undefined) return FALSE
    const n = toNumber(rhs)
    if (n === undefined) return undefined
    const old = o.length
    revise(o, { kind: "slice", source: snapshotArray(m, s, o), start: ZERO }, choose(term("zero", n), ZERO, n), all([o.dense, term("le", n, old)]))
    return validLength(n)
  }
  if (o.kind === "array" && o.length !== undefined && typeof name === "string" && /^(?:0|[1-9]\d*)$/.test(name) && Number(name) < 0xffff_ffff) {
    const ix = literal(Number(name))
    return await writeIndex(m, s, o, ix, rhs)
  }
  if (o.kind === "record" && recv.kind === "ref") s.edits.push({ id: recv.id, key: name, prior: o.fields.get(name), value: rhs })
  if (o.computed) o.computed = [...o.computed, { key: keyValue(name), item: rhs }]
  o.fields.set(name, rhs)
  return TRUE
}
