import { mapAsync } from "../../lang/ts/async"
import { parameters } from "./float-functions"
// A variadic call can supply zero, one or many arguments. Keep a symbolic
// suffix instead of counting the spread expression as one argument.
import { readIndexed, revise, snapshotArray } from "./float-array"
import { clip, relative, truncated } from "./float-collections"
import { tuple } from "./float-enumeration"
import { choosePath, one, type ExprHost } from "./float-expr"
import { spreadSequence } from "./float-spread"
import { lengthsOf, num, OBJECT, toNumber, type ExprFlow, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"
import { choose, constOf, literal, ONE, term, validLength, ZERO, type Term } from "./float-terms"

export type Applied = { state: FlowState; values: readonly Value[]; thrown?: true; tail?: Value }
export const withSpread = async (host: ExprHost, items: readonly import("../../lang/ts").Expression[], p: Applied, frame?: import("./float-model").Frame): Promise<Applied[]> => {
  if (p.thrown) return [p]
  const m = host.model
  return await mapAsync(await spreadSequence(host, p.state, items, "spread arguments", frame), async ({ state, value, thrown }): Promise<Applied> => {
    if (thrown) return { state, values: [value], thrown: true }
    const n = constOf(lengthsOf(value, state))
    if (typeof n === "number" && n <= 32) {
      const elements = await mapAsync(Array.from({ length: n }), async (_, i) => await readIndexed(m, state, value, literal(i)))
      return { state, values: [...p.values, ...elements] }
    }
    return { state, values: p.values, tail: value }
  })
}

// Slice a fresh rest array out of fixed arguments followed by an iterable.
const suffix = (m: FloatModel, s: FlowState, head: readonly Value[], tail: Value, count: Term, skip: number): Value => {
  if (tail.kind === "ref") {
    const source = s.heap.get(tail.id)
    if (source?.kind === "array") tail = snapshotArray(m, s, source)
  }
  if (skip === head.length) return m.allocate(s, "array", "rest", { length: count, view: { kind: "slice", source: tail, start: ZERO } })
  if (skip > head.length) {
    const start = literal(skip - head.length)
    return m.allocate(s, "array", "rest", { length: term("max", ZERO, term("minus", count, start)), view: { kind: "slice", source: tail, start } })
  }
  const list = head.slice(skip)
  const cut = literal(list.length)
  return m.allocate(s, "array", "arguments", { length: term("plus", cut, count), view: { kind: "concat", source: tuple(m, s, "fixed arguments", list), cut, right: tail } })
}
export const parameterValues = async (m: FloatModel, s: FlowState, fn: Fn, head: readonly Value[], tail: Value) => {
  const size = lengthsOf(tail, s)
  if (!size) return
  return await mapAsync(parameters(m.ts, fn), async (p, i) =>
    p.dotDotDotToken ? suffix(m, s, head, tail, size, i) : (head[i] ?? (await readIndexed(m, s, tail, literal(i - head.length))))
  )
}

export const insertSequence = async (m: FloatModel, s: FlowState, recv: Value, method: string, head: readonly Value[], tail: Value): Promise<ExprFlow[] | undefined> => {
  const object = recv.kind === "ref" ? s.heap.get(recv.id) : undefined
  if (!object || object.kind !== "array" || !object.length || recv.kind !== "ref") return
  if (method !== "splice" && method !== "push" && method !== "unshift") return
  if (object.frozen || object.typedArrayKind) return [{ state: s, value: OBJECT, thrown: true }]
  const count = lengthsOf(tail, s)
  if (!count) return
  const at = async (i: number) => head[i] ?? (await readIndexed(m, s, tail, literal(i - head.length)))
  const length = object.length
  let start = method === "push" ? length : ZERO
  let removed = ZERO
  if (method === "splice") {
    const first = toNumber(await at(0))
    const second = toNumber(await at(1))
    if (first === undefined || second === undefined) return
    start = relative(first, length)
    const available = term("minus", length, start)
    const arity = term("plus", literal(head.length), count)
    removed = choose(term("zero", arity), ZERO, choose(term("eq", arity, ONE), available, clip(truncated(second), ZERO, available)))
  }
  const sequence = suffix(m, s, head, tail, count, method === "splice" ? 2 : 0)
  const inserted = lengthsOf(sequence, s)!
  const size = term("plus", term("minus", length, removed), inserted)
  return await choosePath(
    s,
    validLength(size),
    async (ok) => {
      const target = ok.heap.edit(recv.id)
      const source = snapshotArray(m, ok, target)
      revise(target, { kind: "insert", source, start, removed, count: inserted, sequence }, size)
      const result = method === "splice" ? m.allocate(ok, "array", "removed", { length: removed, dense: target.dense, view: { kind: "slice", source, start } }) : num(size)
      return await one(ok, result)
    },
    async (err) => [{ state: err, thrown: true, value: OBJECT }]
  )
}
