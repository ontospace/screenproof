import { mapAsync } from "../../../lang/ts/async"
import type { Node } from "../../../lang/ts"
import { fork, isKind, num, SORT, type Engine, type Fn, type Frame, type Ref, type State } from "./model"
import { printNumber, type Num } from "./numeric"
import { jsnum, sequence } from "./obligations"
import { toNumber } from "./operators"
import { persistentSignature } from "./reentry"

export const sortEffects = async (engine: Engine, initial: State, frame: Frame, site: Node, receiver: Ref, values: readonly Num[], comparator: Fn): Promise<void> => {
  const { model } = engine
  const shape = (state: State): string | undefined => {
    const elements = state.heap.get(receiver.id)?.elements
    if (elements === undefined || elements.some((element) => element !== undefined && (!isKind(element, "number") || element.term.literal === undefined))) return undefined
    return sequence(elements, (element) => (isKind(element, "number") ? `NumericSlot(${jsnum(element.term.literal!)})` : "Hole"))
  }
  interface ComparisonStep {
    readonly value: number
    readonly state: State
  }
  const run = async (s: State, x: Num, y: Num): Promise<ComparisonStep | undefined> => {
    const paths = await engine.invoke(comparator, [num(x), num(y)], undefined, fork(s), { ...frame, pure: true }, site)
    if (paths.length !== 1) return undefined
    const result = paths[0]!
    if (result.state.opaque !== undefined || isKind(result.value, "exception")) return undefined
    const value = toNumber(model, result.state, result.value)?.literal
    if (value !== undefined) return { value, state: result.state }
    return undefined
  }
  const domain = values.flatMap((a) => values.map((b) => ({ a, b })))
  const baseline = await mapAsync(domain, async ({ a, b }) => (await run(initial, a, b))?.value)
  if (baseline.some((v) => v === undefined)) {
    model.issue(SORT, site, "The effectful comparator has a symbolic or incomplete result on its numeric domain.")
    return
  }
  const calls = (a: Num, b: Num): number => baseline[values.indexOf(a) * values.length + values.indexOf(b)]!
  const laws = new Set(
    values.flatMap((a) =>
      values.flatMap((b) => values.map((c) => `ComparatorTripleLaws(${[calls(a, a), calls(a, b), calls(b, a), calls(b, c), calls(a, c)].map(jsnum).join(", ")})`))
    )
  )
  const neutral = { rule: SORT as typeof SORT, site: model.location(site), subject: "sort comparator order" }
  const sign = (value: number): number => (value < 0 ? -1 : value > 0 ? 1 : 0)
  model.emit(initial, {
    ...neutral,
    kind: "ground",
    property: "The initial comparator implements a strict weak order on its numeric domain.",
    violation: "The comparator fails a strict weak order law before any previous comparator calls.",
    proposition: [...laws].join(" && "),
    evidence: { model: "initial effectful comparator domain", firstResults: baseline.map((v) => printNumber(v!)) },
    replay: async () => {
      for (const a of values)
        for (const b of values)
          for (const c of values) {
            const five = [calls(a, a), calls(a, b), calls(b, a), calls(b, c), calls(a, c)].map(sign)
            const [aa, ab, ba, bc, ac] = five as [number, number, number, number, number]
            if (aa !== 0 || ab !== -ba || (ab < 0 && bc < 0 && ac >= 0) || (ab === 0 && bc === 0 && ac !== 0))
              return { triple: [a, b, c].map((n) => printNumber(n.literal!)), signs: five }
          }
      return undefined
    },
  })
  interface Lane {
    readonly state: State
    readonly comparisons: readonly (readonly [number, number])[]
  }
  const signature = (s: State): string => persistentSignature(engine, s, [comparator.env])
  const pending: Lane[] = [{ state: initial, comparisons: [] }]
  const seen = new Set([signature(initial)])
  for (let i = 0; i < pending.length; i++) {
    if (i >= 64) {
      model.issue(SORT, site, "The effectful comparator did not reach a fixed point within 64 captured states.")
      return
    }
    const { state, comparisons } = pending[i]!
    const before = shape(state)
    for (const [index, { a, b }] of domain.entries()) {
      const observed = await run(state, a, b)
      const after = observed === undefined ? undefined : shape(observed.state)
      if (observed === undefined || before === undefined || after === undefined) {
        model.issue(SORT, site, "A comparator transition changes the sort receiver or result outside the projected numeric domain.")
        continue
      }
      const left = a.literal!,
        right = b.literal!,
        expected = baseline[index]!
      const now = [...comparisons, [left, right] as const]
      const witness = async (): Promise<Readonly<Record<string, unknown>> | undefined> => {
        let replay = initial
        for (const [x, y] of now) {
          const p = values.find((v) => Object.is(v.literal, x)),
            q = values.find((v) => Object.is(v.literal, y))
          const step = p === undefined || q === undefined ? undefined : await run(replay, p, q)
          if (step === undefined) return undefined
          replay = step.state
        }
        return {
          previousComparisons: comparisons.map((pair) => pair.map(printNumber)),
          pair: [left, right].map(printNumber),
          firstResult: printNumber(expected),
          laterResult: printNumber(observed.value),
          receiverBefore: before,
          receiverAfter: shape(replay),
        }
      }
      model.emit(state, {
        ...neutral,
        kind: "ground",
        property: "The comparison sign and sort receiver remain stable across explored comparisons.",
        violation: "The comparator can change its result for the same pair or mutate the array being sorted.",
        proposition: `StableSortStep(${jsnum(expected)}, ${jsnum(observed.value)}, ${before}, ${after})`,
        evidence: {
          model: "reachable captured state of successive comparisons",
          a: printNumber(left),
          b: printNumber(right),
          observed: printNumber(observed.value),
          baseline: printNumber(expected),
          steps: now.length,
        },
        replay: witness,
      })
      const key = signature(observed.state)
      if (!seen.has(key)) {
        seen.add(key)
        pending.push({ state: observed.state, comparisons: now })
      }
    }
  }
}
