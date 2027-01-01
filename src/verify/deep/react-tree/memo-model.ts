import { replayValue } from "../../react/scalar-domains"
import { propShapes, MAX_SHAPES } from "./record-shapes"
import { knownArray } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { render } from "../../react/lifecycle"
import { chain, describeValue, done, fork, literal, type RunState, type Value } from "../../react/model"
import { calc, choose, concrete, isReference, knownSame, valueKey } from "../../react/values"
import { DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import type { Fiber } from "./runtime"

const MEMO = "react-memo-unsafe-comparator"
interface Projected {
  readonly name: string
  readonly value: Value
  readonly text: boolean
}

const project = (s: RunState, raw: Value, path = "output"): Projected[] | undefined => {
  const v = concrete(raw)
  if (v.kind === "jsx") {
    if (v.type?.kind !== "literal" && (v.type?.kind !== "api" || v.type.name !== "react:Fragment") && v.type !== undefined) return undefined
    const result: Projected[] = [{ name: `${path}.type`, value: literal(v.tag), text: false }]
    for (const [key, property] of [...v.props].sort(([a], [b]) => a.localeCompare(b))) {
      if (key === "children") continue
      const resolved = concrete(property)
      if (isReference(resolved) || (resolved.kind === "atom" && resolved.type === "unknown")) return undefined
      result.push({ name: `${path}.${key}`, value: resolved, text: false })
    }
    for (const [i, child] of v.children.entries()) {
      const nested = project(s, child, `${path}.children[${i}]`)
      if (nested === undefined) return undefined
      result.push(...nested)
    }
    return result
  }
  const array = knownArray(s, v)
  if (array !== undefined) {
    const sequence = array.map((item, index) => project(s, item, `${path}[${index}]`))
    return sequence.some((child) => child === undefined) ? undefined : sequence.flatMap((child) => child!)
  }
  if ((v.kind === "atom" && (v.type === "unknown" || v.origin === "opaque")) || isReference(v)) return undefined
  const absent = (v.kind === "literal" && (v.value == null || typeof v.value === "boolean")) || (v.kind === "atom" && v.type === "boolean")
  return absent ? [] : [{ name: path, value: v, text: true }]
}

const numberValue = (raw: Value): boolean => {
  const v = concrete(raw)
  if (v.kind === "literal") return typeof v.value === "number"
  if (v.kind === "atom") return v.type === "number"
  return v.kind === "calc" && ["+", "-", "*", "/", "%", "ceil", "floor", "trunc", "abs"].includes(v.op) && v.args.every(numberValue)
}

const textDiff = async (state: RunState, first: Value, second: Value) => {
  const a = concrete(first)
  const b = concrete(second)
  if (knownSame(a, b) === true) return done(state, literal(false))
  if (a.kind === "literal" && b.kind === "literal") return done(state, literal(String(a.value) !== String(b.value)))
  if (!numberValue(a) || !numberValue(b)) return done(state, calc("!", calc("same", calc("string", a), calc("string", b))))
  return await chain(choose(state, calc("same", a, literal(NaN))), async (s, isNan) => done(s, isNan ? calc("!", calc("same", b, literal(NaN))) : calc("!==", a, b)))
}

/** Object.is assumptions justify congruence of deterministic JS operations, including the zero sign. */
const substituteIdentical = (state: RunState, value: Value): Value => {
  const equivalents = new Map<string, Value>()
  for (const { test, positive } of state.choices.values()) {
    if (!positive || test.kind !== "calc" || (test.op !== "same" && test.op !== "===")) continue
    const [left, right] = test.args
    if (left === undefined || right === undefined) continue
    if (
      test.op === "===" &&
      ![left, right].every((raw) => {
        const value = concrete(raw)
        return (
          (value.kind === "atom" && (value.type === "string" || value.type === "boolean")) ||
          (value.kind === "literal" && (typeof value.value === "string" || typeof value.value === "boolean"))
        )
      })
    )
      continue
    const a = valueKey(concrete(left))
    const b = valueKey(concrete(right))
    if (a > b) equivalents.set(a, right)
    else if (b > a) equivalents.set(b, left)
  }
  const apply = (raw: Value, path: Set<string>): Value => {
    const v = concrete(raw)
    const key = valueKey(v)
    const replacement = equivalents.get(key)
    if (replacement !== undefined && !path.has(key)) return apply(replacement, new Set([...path, key]))
    return v.kind === "calc" ? calc(v.op, ...v.args.map((item) => apply(item, path))) : v
  }
  return apply(value, new Set())
}

export const checkMemo = async (fiber: Fiber, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const wrapper = fiber.wrapper
  if (wrapper?.comparator === undefined || wrapper.wrapper === undefined) return
  const { rt } = fiber
  const site = wrapper.wrapper
  const comparator = wrapper.comparator
  if (comparator.kind !== "function") {
    evidence.incomplete(MEMO, site, rt.component.name, "The custom memo comparator has no resolved source body.")
    return
  }
  const param = rt.component.fn.parameters[0]
  if (param === undefined) return
  const type = await rt.program.checker.getTypeAtLocation(param.name)
  const input = fork(fiber.state)
  input.stateSlots = new Map()
  input.refSlots = new Map()
  input.memoSlots = new Map()
  input.updates = []
  const previous = await propShapes(rt, input, type, param, "previous props", 0)
  if (previous === undefined) {
    evidence.incomplete(MEMO, site, rt.component.name, "Memo inputs exceed the model for bounded plain typed records.")
    return
  }
  let size = 0
  for (const a of previous) {
    const incoming = await propShapes(rt, a.state, type, param, "next props", 0)
    if (incoming === undefined) {
      evidence.incomplete(MEMO, site, rt.component.name, "Next memo inputs have unresolved types.")
      return
    }
    for (const b of incoming) {
      if (size++ >= MAX_SHAPES) {
        evidence.incomplete(MEMO, site, rt.component.name, `The comparator exceeded ${MAX_SHAPES} prop shape pairs.`)
        return
      }
      const state = fork(b.state)
      state.phase = "render"
      for (const compared of await invoke(rt, state, rt.global, site, comparator, [a.value, b.value])) {
        const newGap = [...compared.state.gaps].find(([key]) => !b.state.gaps.has(key))?.[1].reason
        if (compared.kind === "throw") {
          await evidence.obligation(rt, opts, MEMO, site, compared.state, literal(true), "", (inputs) => ({
            message: "The custom memo comparator throws on a supported prop shape.",
            counterexample: withInputs(`React compares previous and next props -> ${describeValue(compared.value)}.`, inputs),
          }))
          continue
        }
        if (compared.kind !== "done" || newGap !== undefined) {
          evidence.incomplete(MEMO, site, rt.component.name, newGap ?? "The comparator does not complete synchronously.")
          continue
        }
        for (const choice of choose(compared.state, compared.value)) {
          if (choice.kind !== "done") continue
          // Only accepted pairs can skip a render. A rejected pair does not
          // establish any part of the implication for the accepted domain.
          if (!choice.value) continue
          const outputs = await chain(
            await render(rt, choice.state, [a.value], fiber.closure),
            async (before, old) => await chain(await render(rt, before, [b.value], fiber.closure), async (after, next) => done(after, [old, next] as const))
          )
          for (const rendered of outputs) {
            if (rendered.kind !== "done") {
              evidence.incomplete(MEMO, site, rt.component.name, "A compared render does not complete.")
              continue
            }
            const old = project(rendered.state, rendered.value[0].output)
            const next = project(rendered.state, rendered.value[1].output)
            if (old === undefined || next === undefined) {
              evidence.incomplete(MEMO, site, rt.component.name, "Compared output includes opaque or structured behavior outside the host projection.")
              continue
            }
            const oldBy = new Map(old.map((row) => [row.name, row]))
            const nextBy = new Map(next.map((row) => [row.name, row]))
            const items = new Set([...oldBy.keys(), ...nextBy.keys()])
            // A bailout is unsound if *any* observed part differs.
            // Keep the guards for numeric text and the structural changes
            // together so the certificate covers the complete projection.
            type Change = { name: string; test: Value }
            let comparisons = done<readonly Change[]>(rendered.state, [])
            for (const item of items) {
              const x = oldBy.get(item)
              const y = nextBy.get(item)
              const left = x === undefined ? undefined : substituteIdentical(rendered.state, x.value)
              const right = y === undefined ? undefined : substituteIdentical(rendered.state, y.value)
              comparisons = await chain(comparisons, async (current, prior) => {
                const diff =
                  left === undefined || right === undefined
                    ? done(current, literal(true))
                    : x?.text === true && y?.text === true
                      ? await textDiff(current, left, right)
                      : done(current, calc("!", calc("same", left, right)))
                return await chain(diff, async (state, test) => done<readonly Change[]>(state, [...prior, { name: item, test }]))
              })
              if (comparisons.length > 256) {
                evidence.incomplete(MEMO, site, rt.component.name, "The host projection has more than 256 numeric text partitions.")
                comparisons = []
                break
              }
            }
            for (const result of comparisons) {
              if (result.kind !== "done") continue
              const differs = result.value.reduce<Value>((acc, c) => calc("or", acc, c.test), literal(false))
              await evidence.obligation(
                rt,
                opts,
                MEMO,
                site,
                result.state,
                differs,
                "Each accepted prop pair preserves the complete rendered host projection.",
                (inputs, assignments) => {
                  const item =
                    result.value.find((c) => {
                      const test = replayValue(c.test, assignments)
                      return test.kind === "literal" && test.value === true
                    })?.name ?? "output"
                  const read = (row: Projected | undefined) => (row ? describeValue(replayValue(row.value, assignments)) : "absent")
                  return {
                    message: "The comparator skips a rerender even though " + item + " changes.",
                    counterexample: withInputs("Comparator returns true and " + item + " changes from " + read(oldBy.get(item)) + " to " + read(nextBy.get(item)), inputs),
                  }
                }
              )
            }
          }
        }
      }
    }
  }
}
