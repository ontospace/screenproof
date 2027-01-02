// Array callbacks share the caller's store. An exact prefix is followed by
// an arbitrary remaining iteration, with a separate proof obligation for
// the latter. A short-circuiting predicate can cut off that suffix.
import { applyFunction, type Callable } from "./float-functions"
import type { CallExpression } from "../../lang/ts"
import { hasIndex, readIndexed } from "./float-array"
import { widenPriorVisits } from "./float-iteration-effects"
import { observeGroup } from "./float-collections"
import { one, step, type ExprHost } from "./float-expr"
import { bool, fork, lengthsOf, num, OBJECT, truthOf, UNDEF, value, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { all, choose, constOf, FALSE, literal, not, ONE, term, TRUE, validIndex, validLength, type Term } from "./float-terms"

type Cursor = { state: FlowState; values: Value[]; acc?: Value; holes?: readonly number[]; unknownTail?: true }
export const iterates = new Set(["find", "findLast", "findIndex", "findLastIndex", "some", "every", "map", "forEach", "filter", "reduce", "reduceRight", "flatMap"])

export const runIteration = async (
  host: ExprHost,
  node: CallExpression,
  recv: Value,
  method: string,
  fn: Callable,
  args: readonly Value[],
  input: FlowState,
  readOnly: boolean,
  frame?: Frame
): Promise<ExprFlow[]> => {
  const m = host.model
  const size = lengthsOf(recv, input)!
  const concrete = constOf(size)
  const fold = method === "reduce" || method === "reduceRight"
  const reverse = method === "findLast" || method === "findLastIndex" || method === "reduceRight"
  const find = method === "find" || method === "findLast",
    search = method === "findIndex" || method === "findLastIndex"
  const early = find || search || method === "some" || method === "every"
  const id = recv.kind === "ref" ? recv.id : -1
  const done: ExprFlow[] = []
  const name = node.getText()
  const at = (ordinal: Term) => (reverse ? term("minus", term("minus", size, ONE), ordinal) : ordinal)
  const complete = (c: Cursor, ret?: Value) => {
    if (ret !== undefined) done.push({ state: c.state, value: ret })
    else if (fold) done.push(c.acc ? { state: c.state, value: c.acc } : { state: c.state, value: OBJECT, thrown: true })
    else if (method === "map" || method === "filter" || method === "flatMap") {
      const fields = new Map(c.values.map((x, i) => [String(i), x]))
      if (c.unknownTail) {
        const length = m.fresh(name + " length", "Float64", false)
        c.state.domains.push(validLength(length), term("ge", length, literal(c.values.length)))
        done.push({ state: c.state, value: m.allocate(c.state, "array", name, { fields, length, openFields: true, sample: m.unknown("flatMap remaining elements") }) })
        return
      }
      const sparse = c.holes?.length ? { dense: FALSE, holes: c.holes } : {}
      done.push({ state: c.state, value: m.allocate(c.state, "array", name, { fields, length: literal(fields.size), ...sparse }) })
    } else done.push({ state: c.state, value: search ? num(-1) : method === "every" || method === "some" ? bool(method === "every") : UNDEF })
  }
  const call = async (cursor: Cursor, i: Term, element: Value): Promise<ExprFlow[]> => {
    const { state, acc } = cursor
    let linked = await one(state, UNDEF)
    for (const [objectId, object] of state.heap) {
      const group = object.grouping
      if (object.epoch !== 0 || object.written || group?.source !== id || group.epoch !== state.heap.get(id)?.epoch) continue
      linked = await step(
        linked,
        async (entered) =>
          await step(await applyFunction(host, group.callback, node, [element, num(i)], entered, frame), async (out, key) => {
            if (!out.heap.has(objectId)) return await one(out, UNDEF)
            const n = m.fresh("grouped elements length", "Float64", false)
            out.domains.push(validLength(n), term("ge", n, ONE), term("le", n, size))
            observeGroup(out, out.heap.edit(objectId), key, m.allocate(out, "array", "grouped elements", { length: n, openFields: true }))
            return await one(out, UNDEF)
          })
      )
    }
    const params = fold ? [acc ?? m.unknown("accumulator"), element, num(i), recv] : [element, num(i), recv]
    return await step(linked, async (entered) => {
      const local = frame && (await host.iterationBody?.(fn, node, params, entered, frame))
      return local ?? (await applyFunction(host, fn, node, params, entered, frame, fold ? undefined : args[1]))
    })
  }

  const suffix = async (cursor: Cursor, k: number) => {
    const { state, values } = cursor
    const ordinal = m.fresh(name + " iteration", "Float64", true)
    const i = at(ordinal)
    const lower = literal(k)
    const sample = fork(state, all([validIndex(ordinal, size), term("ge", ordinal, lower)]))
    const owner = state.heap.get(id)
    // A pure, total callback on a dense array is reached at every index.
    // Other suffixes may establish universal results, but not reachability.
    const candidate = readOnly && !early && !fold && owner !== undefined && constOf(owner.dense) === true
    if (!readOnly) await widenPriorVisits(m, sample, fn.fn, recv, method)
    if (!candidate) sample.concrete = false
    if (!find && !search) sample.facts.push(hasIndex(m, sample, recv, i))
    const count = m.obligations.length,
      edges = m.recursion.length
    const cases = await call({ state: sample, values: [], ...(fold ? { acc: m.unknown("prior accumulator") } : {}) }, i, await readIndexed(m, sample, recv, i))
    const total =
      candidate &&
      cases.length > 0 &&
      m.recursion.length === edges &&
      cases.every((p) => !p.thrown && p.state.gaps.size === 0 && p.state.effects === state.effects && p.state.loopFacts.length === state.loopFacts.length)
    if (!total) {
      for (const o of m.obligations.slice(count)) o.state.concrete = false
      for (const edge of m.recursion.slice(edges)) edge.state.concrete = false
    }
    for (const path of cases) if (path.thrown) done.push(path)
    if (!readOnly) {
      await widenPriorVisits(m, state, fn.fn, recv, method)
      state.concrete = false
    }
    if (!total && cases.some((c) => c.thrown)) state.concrete = false
    const product = (length: Term, sample: Value) => {
      const sparse =
        method === "map" && (!candidate || cursor.holes?.length)
          ? { dense: FALSE, slots: { end: values.length, present: new Set(values.flatMap((_, i) => (cursor.holes?.includes(i) ? [] : [i]))) } }
          : {}
      return m.allocate(state, "array", name, { length, sample, openFields: true, fields: new Map(values.map((v, i) => [String(i), v])), ...sparse })
    }
    if (method === "map") {
      const current = cases.length === 1 && total ? cases[0]!.value : undefined
      const unknown = m.unknown(name + " mapped element")
      let item = unknown
      if (current !== undefined) {
        if (
          current.kind === "nil" ||
          ((current.kind === "number" || current.kind === "bool") && current.scalar.kind === "literal" && current.undef.kind === "literal" && current.nil.kind === "literal")
        )
          item = current
        else item = value(unknown, current.nil.kind === "literal" ? current.nil : unknown.nil, current.undef.kind === "literal" ? current.undef : unknown.undef)
      }
      complete(cursor, product(size, item))
    } else if (method === "filter" || method === "flatMap") {
      const length = m.fresh(name + " length", "Float64", false)
      const limit = method === "filter" ? term("le", length, size) : TRUE
      state.domains.push(validLength(length), term("ge", length, literal(values.length)), limit)
      complete(cursor, product(length, m.unknown("remaining elements")))
    } else if (search) {
      const pos = m.fresh(name + " found at", "Float64", false)
      const result = choose(all([validIndex(pos, size), term("ge", pos, lower)]), at(pos), literal(-1))
      complete(cursor, num(result))
    } else if (fold || find) complete(cursor, m.unknown(name + " result"))
    else if (early) complete(cursor, bool(m.fresh(name + " aggregate", "Bool", false)))
    else complete(cursor, UNDEF)
  }
  let paths: Cursor[] = [{ state: input, values: [], ...(fold && args[1] !== undefined ? { acc: args[1] } : {}) }]
  const exact = typeof concrete === "number" ? Math.min(concrete, 24) : 1
  for (let k = 0; paths.length; k++) {
    const next: Cursor[] = []
    const index = at(literal(k))
    for (const c of paths) {
      const more = term("gt", size, literal(k))
      if (constOf(more) !== true) complete({ ...c, state: fork(c.state, not(more)) })
      if (constOf(more) === false) continue
      const st = constOf(more) === true ? c.state : fork(c.state, more)
      if (k >= exact || paths.length > 16 || !m.canStep(st)) {
        await suffix({ ...c, state: st }, k)
        continue
      }
      const has = find || search ? TRUE : hasIndex(m, st, recv, index)
      if (constOf(has) !== true) {
        const gap = method === "map" ? { values: [...c.values, UNDEF], holes: [...(c.holes ?? []), k] } : {}
        next.push({ ...c, state: fork(st, not(has)), ...gap })
      }
      if (constOf(has) === false) continue
      const entered = constOf(has) === true ? st : fork(st, has)
      const item = await readIndexed(m, entered, recv, index)
      if (fold && !c.acc) {
        next.push({ ...c, state: entered, acc: item })
        continue
      }
      for (const path of await call({ ...c, state: entered }, index, item)) {
        if (path.thrown) {
          done.push(path)
          continue
        }
        const { state, value: ret } = path
        const advance = (s: FlowState, v: Value[] = c.values) => next.push({ ...c, state: s, values: v })
        if (fold) next.push({ state, values: c.values, acc: ret })
        else if (method === "map") advance(state, [...c.values, ret])
        else if (method === "flatMap") {
          // Once the expansion is unknown only the exact prefix remains
          // available. Continue visiting later input slots for their effects.
          if (c.unknownTail) {
            advance(state)
            continue
          }
          const nested = ret.kind === "ref" ? state.heap.get(ret.id) : undefined
          if (nested?.kind === "array" && !nested.typedArrayKind && nested.length) {
            const n = constOf(nested.length)
            if (typeof n === "number" && n <= 32) {
              const expanded = [...c.values]
              let unknown = false
              for (let j = 0; j < n; j++) {
                const index = literal(j)
                const present = constOf(hasIndex(m, state, ret, index))
                if (present === true) expanded.push(await readIndexed(m, state, ret, index))
                else if (present !== false) {
                  unknown = true
                  break
                }
              }
              if (unknown) {
                state.gaps.add("variable flatMap expansion")
                next.push({ state, values: expanded, unknownTail: true })
              } else advance(state, expanded)
            } else {
              state.gaps.add("variable flatMap expansion")
              next.push({ ...c, state, unknownTail: true })
            }
          } else if (ret.kind === "opaque") {
            state.gaps.add("unknown flatMap output shape")
            next.push({ ...c, state, unknownTail: true })
          } else advance(state, [...c.values, ret])
        } else if (method === "filter" || early) {
          const hit = method === "every" ? not(truthOf(ret)) : truthOf(ret)
          if (constOf(hit) !== false) {
            const yes = constOf(hit) === true ? state : fork(state, hit)
            if (method === "filter") advance(yes, [...c.values, item])
            else complete({ ...c, state: yes }, search ? num(index) : find ? item : bool(method === "some"))
          }
          if (constOf(hit) !== true) advance(constOf(hit) === false ? state : fork(state, not(hit)))
        } else advance(state)
      }
    }
    paths = next
  }
  return done
}
