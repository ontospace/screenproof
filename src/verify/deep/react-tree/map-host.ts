import type { TsNode } from "../../ast-utils"
import { arrayValue, heapAlloc, heapKey, knownArray, readMember, writeMember } from "../../react/bindings"
import { done, gap, literal, opaque, UNDEFINED, type Runtime, type RunState, type Value } from "../../react/model"
import { concrete, knownSame } from "../../react/values"

type Pair = readonly [Value, Value]
type Heap = Extract<Value, { kind: "heap" }>
export const MAP_DATA = "@@screenproof/MapData"
export const sameValueZero = (a: Value, b: Value): boolean | undefined => {
  const left = concrete(a)
  const right = concrete(b)
  if (left.kind === "literal" && right.kind === "literal") return left.value === right.value || Object.is(left.value, right.value)
  return knownSame(left, right)
}

const locate = (pairs: readonly Pair[], raw: Value): number | undefined => {
  let uncertain = false
  for (const [i, [key]] of pairs.entries()) {
    const same = sameValueZero(key, raw)
    if (same === true) return i
    if (same === undefined) uncertain = true
  }
  return uncertain ? undefined : -1
}
const normalize = (v: Value): Value => {
  const x = concrete(v)
  return x.kind === "literal" && x.value === 0 ? literal(0) : v
}
const pack = (s: RunState, pairs: readonly Pair[]) =>
  arrayValue(
    s,
    pairs.map((p) => arrayValue(s, p))
  )
const unpack = (s: RunState, a: Value): Pair[] | undefined => {
  const entries = knownArray(s, a)
  if (!entries) return undefined
  const pairs: Pair[] = []
  for (const e of entries) {
    const kv = knownArray(s, e)
    if (!kv) return undefined
    pairs.push([normalize(kv[0] ?? UNDEFINED), kv[1] ?? UNDEFINED])
  }
  return pairs
}

export const mapEntries = (s: RunState, h: Heap) => {
  if (h.intrinsic !== "Map") return undefined
  const stored = s.heap.get(heapKey(h.id, MAP_DATA))
  return stored && unpack(s, stored)
}
export const constructMap = (s: RunState, n: TsNode, arg: Value) => {
  const input = concrete(arg)
  const rows = input.kind === "literal" && input.value == null ? [] : unpack(s, input)
  const pairs: Pair[] = []
  const unresolved = () => {
    gap(s, n, "Map initializer needs an executable iterator and determinate key equalities.")
    return done(s, opaque(s, n))
  }
  if (!rows) return unresolved()
  for (const pair of rows) {
    const i = locate(pairs, pair[0])
    if (i === undefined) return unresolved()
    if (i < 0) pairs.push(pair)
    else pairs[i] = pair
  }
  return done<Value>(s, { ...heapAlloc(s, "object", [[MAP_DATA, pack(s, pairs)]]), intrinsic: "Map" })
}

export const mapOperation = async (rt: Runtime, s: RunState, n: TsNode, h: Heap, method: string, args: readonly Value[]) => {
  const pairs = unpack(s, await readMember(rt, s, h, MAP_DATA, n))
  const key = normalize(args[0] ?? UNDEFINED)
  const index = method === "clear" ? -1 : pairs && locate(pairs, key)
  if (!pairs || index === undefined) {
    gap(s, n, "Map key membership has no single solution.")
    if (method === "set" || method === "delete") writeMember(s, h, MAP_DATA, opaque(s, n), n)
    return done(s, opaque(s, n))
  }
  if (method === "has") return done(s, literal(index >= 0))
  const observe = (k: Value, before: Value, value: Value, operation: "lookup" | "assign") => {
    s.events?.push({ kind: "map-entry", operation, node: n, phase: s.phase, receiver: h.id, key: k, value, before })
  }
  const before = pairs[index]?.[1] ?? UNDEFINED
  if (method === "get") {
    observe(key, before, before, "lookup")
    return done(s, before)
  }
  if (method === "delete" && index < 0) return done(s, literal(false))
  if (method === "clear") {
    if (!pairs.length) return done(s, UNDEFINED)
    for (const [k, v] of pairs) observe(k, v, UNDEFINED, "assign")
    pairs.length = 0
  } else if (method === "delete") {
    observe(key, before, UNDEFINED, "assign")
    pairs.splice(index, 1)
  } else {
    const next = args[1] ?? UNDEFINED
    observe(key, before, next, "assign")
    if (index >= 0 && knownSame(before, next) === true) return done(s, h)
    pairs[index < 0 ? pairs.length : index] = [key, next]
  }
  writeMember(s, h, MAP_DATA, pack(s, pairs), n)
  return done(s, method === "set" ? h : method === "clear" ? UNDEFINED : literal(true))
}
