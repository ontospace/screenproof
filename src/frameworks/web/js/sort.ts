import type { Node } from "../../../lang/ts"
import { fork, isKind, noProperties, num, SORT, step, unknown, widen, type Engine, type Frame, type State, type Steps, type Value } from "./model"
import { all, and, choose, compare, constant, implies, inputTerm, negate, printNumber, sign, type Num, type Witness } from "./numeric"
import { jsnum, sequence } from "./obligations"
import { sortEffects } from "./sort-state"
import { toNumber } from "./operators"

interface PairResult {
  readonly raw: Num
  readonly sign: Num
}
const capturedMutation = "Comparator changes captured state."
const projectPair = async (engine: Engine, s: State, f: Frame, n: Node, comparator: Value, a: Num, b: Num): Promise<PairResult | string> => {
  const start = fork(s, constant<boolean>(true))
  const paths = await engine.invoke(comparator, [num(a), num(b)], undefined, start, { ...f, pure: true }, n)
  if (paths.length === 0 || paths.length > 32) return "Comparator lowering exceeded 32 feasible branch alternatives."
  let raw: Num | undefined
  for (const { state, value } of paths.toReversed()) {
    if (state.opaque !== undefined || isKind(value, "exception") || isKind(value, "unknown")) return state.opaque ?? "A comparator call can throw or return an unresolved value."
    if ([...s.cells].some(([id, value]) => state.cells.get(id) !== value) || [...s.heap].some(([id, value]) => state.heap.get(id) !== value)) {
      return capturedMutation
    }
    if (
      [...state.path.inputs].some(
        ([id]) =>
          !a.inputs.has(id) &&
          !b.inputs.has(id) &&
          !s.path.inputs.has(id) &&
          ![...s.cells.values()].some((v) => (isKind(v, "number") || isKind(v, "bool")) && v.term.inputs.has(id))
      )
    ) {
      return "A comparator branch depends on a newly allocated nondeterministic input."
    }
    const returned = toNumber(engine.model, state, value)
    if (returned === undefined) return "The comparator's result has unresolved Number coercion."
    raw = raw === undefined ? returned : choose(state.path, returned, raw)
  }
  if (raw === undefined) return "A comparator completion was unavailable."
  return { raw, sign: sign(raw) }
}

const lawFailure = (a: number, b: number, c: number, aa: number, ab: number, ba: number, bc: number, ac: number): Record<string, unknown> | undefined => {
  const triple = [a, b, c].map(printNumber)
  const signs = { aa, ab, ba, bc, ac }
  if (aa !== 0) return { law: "reflexive equality", triple, signs }
  if (ab !== -ba) return { law: "opposite comparison sign", triple, signs }
  if (ab < 0 && bc < 0 && !(ac < 0)) return { law: "transitive strict order", triple, signs }
  if (ab === 0 && bc === 0 && ac !== 0) return { law: "transitive comparator equality", triple, signs }
  return undefined
}

export const sortCall = async (e: Engine, s: State, f: Frame, site: Node, receiver: Value, comparator: Value, copy: boolean): Promise<Steps> => {
  const { model } = e
  const array = isKind(receiver, "ref") ? s.heap.get(receiver.id) : undefined
  const elements = array?.elements
  if (comparator === undefined && elements !== undefined) {
    if (elements.some((item) => typeof item === "object" && item !== null && (!isKind(item, "number") || item.term.literal === undefined)))
      return step(s, unknown("Default sort needs modelable array elements."))
    const sorted = elements.toSorted((a, b) =>
      String(isKind(a, "number") ? a.term.literal : a) < String(isKind(b, "number") ? b.term.literal : b)
        ? -1
        : String(isKind(a, "number") ? a.term.literal : a) > String(isKind(b, "number") ? b.term.literal : b)
          ? 1
          : 0
    )
    if (!copy && isKind(receiver, "ref") && array !== undefined) s.heap.set(receiver.id, { ...array, elements: sorted })
    return step(s, copy ? model.alloc(s, { kind: "array", properties: noProperties, elements: sorted }) : receiver)
  }
  if (comparator === undefined) return step(s, unknown("The sort receiver has unresolved elements."))
  if (!isKind(comparator, "function") && !isKind(comparator, "intrinsic")) {
    model.issue(SORT, site, "The callable comparator could not be resolved to lowered source.")
    return step(s, unknown("The comparator is unresolved."))
  }
  const basic = {
    rule: SORT as typeof SORT,
    site: model.location(site),
    subject: "sort comparator order",
    property: "The comparator induces a strict weak order under the JavaScript sort result conversion.",
    violation: "The comparator violates a strict weak order law for reachable array elements.",
  }
  if (elements !== undefined && elements.every((v) => v === undefined || isKind(v, "number"))) {
    const values = [...new Set(elements.flatMap((value) => (isKind(value, "number") ? [value.term] : [])))]
    if (values.length > 10) {
      model.issue(SORT, site, "The explicit numeric array has more than 10 distinct comparator inputs.")
      return step(s, unknown("The comparator domain needs a larger explicit model."))
    }
    const pairs: Map<Num, Map<Num, PairResult>> = new Map()
    for (const left of values) {
      const row = new Map<Num, PairResult>()
      for (const right of values) {
        const compared = await projectPair(e, s, f, site, comparator, left, right)
        if (typeof compared === "string") {
          if (compared === capturedMutation && isKind(receiver, "ref") && isKind(comparator, "function") && values.every((value) => value.literal !== undefined)) {
            await sortEffects(e, s, f, site, receiver, values, comparator)
            return step(widen(s, "The effectful comparator leaves implementation-dependent captured state after sorting."), unknown("Effectful sort result is unresolved."))
          }
          model.issue(SORT, site, compared)
          return step(s, unknown(compared))
        }
        row.set(right, compared)
      }
      pairs.set(left, row)
    }
    const pair = (a: Num, b: Num): PairResult => pairs.get(a)!.get(b)!
    const ground = values.every((value) => value.literal !== undefined) && [...pairs.values()].every((row) => [...row.values()].every((p) => p.raw.literal !== undefined))
    if (ground && values.length > 0) {
      const matrix = sequence(values, (a) => sequence(values, (b) => jsnum(pair(a, b).raw.literal!)))
      const cases = new Set(
        values.flatMap((a) =>
          values.flatMap((b) =>
            values.map((c) => `ComparatorTripleLaws(${[pair(a, a), pair(a, b), pair(b, a), pair(b, c), pair(a, c)].map((p) => jsnum(p.raw.literal!)).join(", ")})`)
          )
        )
      )
      const replay = async (): Promise<Record<string, unknown> | undefined> => {
        for (const a of values)
          for (const b of values)
            for (const c of values) {
              const raw = [pair(a, a), pair(a, b), pair(b, a), pair(b, c), pair(a, c)].map((item) => item.raw.eval(new Map()))
              const signs = raw.map((n) => (n < 0 ? -1 : n > 0 ? 1 : 0))
              const failure = lawFailure(a.literal!, b.literal!, c.literal!, signs[0]!, signs[1]!, signs[2]!, signs[3]!, signs[4]!)
              if (failure !== undefined) return { ...failure, raw: raw.map(printNumber) }
            }
        return undefined
      }
      model.emit(s, {
        ...basic,
        kind: "ground",
        proposition: [...cases].join(" && "),
        evidence: { model: "explicit binary64 sort domain", domain: values.map((v) => printNumber(v.literal!)), comparisonTable: matrix },
        replay,
      })
      if ((await replay()) !== undefined) return step(widen(s, "An inconsistent comparator leaves implementation-dependent sort order."), unknown("Inconsistent sort result."))
      const sorted = elements.toSorted((a, b) => (isKind(a, "number") && isKind(b, "number") ? pair(a.term, b.term).sign.literal! : 0))
      if (!copy && isKind(receiver, "ref") && array !== undefined) s.heap.set(receiver.id, { ...array, elements: sorted })
      return step(s, copy ? model.alloc(s, { kind: "array", properties: noProperties, elements: sorted }) : receiver)
    }
    if (values.length === 0) return step(s, receiver)
    const condition = all(
      values.flatMap((a) => values.flatMap((b) => values.map((c) => laws(pair(a, a).sign, pair(a, b).sign, pair(b, a).sign, pair(b, c).sign, pair(a, c).sign))))
    )
    model.emit(s, {
      ...basic,
      kind: "symbolic",
      condition,
      evidence: { model: "symbolic binary64 sort values", size: values.length },
      replay: async (w) => {
        for (const a of values)
          for (const b of values)
            for (const c of values) {
              const failed = failAt(a, b, c, pair, w)
              if (failed !== undefined) return failed
            }
        return undefined
      },
    })
    return step(s, unknown("The symbolic sort output order is unresolved."))
  }
  if (isKind(receiver, "number-array")) {
    const variables = ["a", "b", "c"].map((name) => inputTerm<number>({ id: `f${model.id()}`, name, sort: "number" }))
    const [a, b, c] = variables as [Num, Num, Num]
    const aa = await projectPair(e, s, f, site, comparator, a, a),
      ab = await projectPair(e, s, f, site, comparator, a, b),
      ba = await projectPair(e, s, f, site, comparator, b, a)
    const bc = await projectPair(e, s, f, site, comparator, b, c),
      ac = await projectPair(e, s, f, site, comparator, a, c)
    if (typeof aa === "string" || typeof ab === "string" || typeof ba === "string" || typeof bc === "string" || typeof ac === "string") {
      const failure = [aa, ab, ba, bc, ac].find((v) => typeof v === "string") ?? "Unresolved comparator."
      model.issue(SORT, site, failure)
      return step(s, unknown(failure))
    }
    const condition = laws(aa.sign, ab.sign, ba.sign, bc.sign, ac.sign)
    model.emit(s, {
      ...basic,
      kind: "symbolic",
      condition,
      evidence: { model: "binary64 sort laws on numeric array inputs", inputArray: receiver.name },
      replay: async (w) => {
        const raw = [aa, ab, ba, bc, ac].map((p) => p.raw.eval(w))
        const signs = raw.map((n) => (n < 0 ? -1 : n > 0 ? 1 : 0))
        const failure = lawFailure(a.eval(w), b.eval(w), c.eval(w), signs[0]!, signs[1]!, signs[2]!, signs[3]!, signs[4]!)
        return failure === undefined ? undefined : { ...failure, raw: raw.map(printNumber) }
      },
    })
    return step(s, receiver)
  }
  model.issue(SORT, site, "Sort element values or receiver identity are outside the numeric array model.")
  return step(s, unknown("Unsupported sort receiver."))
}

const laws = (aa: Num, ab: Num, ba: Num, bc: Num, ac: Num) => {
  const zero = constant<number>(0)
  return all([
    compare("==", aa, zero),
    compare("==", ab, negate(ba)),
    implies(and(compare("<", ab, zero), compare("<", bc, zero)), compare("<", ac, zero)),
    implies(and(compare("==", ab, zero), compare("==", bc, zero)), compare("==", ac, zero)),
  ])
}
const failAt = (a: Num, b: Num, c: Num, pair: (x: Num, y: Num) => PairResult, w: Witness): Record<string, unknown> | undefined => {
  const raw = [pair(a, a), pair(a, b), pair(b, a), pair(b, c), pair(a, c)].map((p) => p.raw.eval(w))
  const signs = raw.map((n) => (n < 0 ? -1 : n > 0 ? 1 : 0))
  const failed = lawFailure(a.eval(w), b.eval(w), c.eval(w), signs[0]!, signs[1]!, signs[2]!, signs[3]!, signs[4]!)
  return failed === undefined ? undefined : { ...failed, raw: raw.map(printNumber) }
}
