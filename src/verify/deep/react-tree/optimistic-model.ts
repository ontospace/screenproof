import { knownArray } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { chain, describeValue, fork, literal, type FnValue, type RunState, type Value } from "../../react/model"
import { calc, concrete, knownSame } from "../../react/values"
import { decide, type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { apiName, calls, type Fiber } from "./runtime"

import { replayValue } from "../../react/scalar-domains"
import { parameterShapes, projectRows, replayIssue } from "./optimistic-rows"
import { MAX_SHAPES } from "./record-shapes"

const OPT = "concurrent-optimistic-rollback-clobber"

type Call = ReturnType<typeof calls>[number]

const compare = (state: RunState, before: Value, after: Value, depth = 0): readonly { readonly changed: Value; readonly a: Value; readonly b: Value }[] | undefined => {
  if (depth >= 5) return undefined
  const a = concrete(before)
  const b = concrete(after)
  if (knownSame(a, b) === true) return []
  const x = knownArray(state, a)
  const y = knownArray(state, b)
  if (x !== undefined && y !== undefined) {
    if (x.length !== y.length) return [{ changed: literal(true), a, b }]
    const pairs = x.map((value, i) => compare(state, value, y[i]!, depth + 1))
    return pairs.some((row) => row === undefined) ? undefined : pairs.flatMap((row) => row!)
  }
  if (a.kind === "heap" && b.kind === "heap") {
    const properties = (id: string) =>
      new Map(
        [...state.heap].flatMap(([address, value]) => {
          const [parent, property] = JSON.parse(address) as [string, string]
          return parent === id ? [[property, value] as const] : []
        })
      )
    const prev = properties(a.id)
    const next = properties(b.id)
    const keys = new Set([...prev.keys(), ...next.keys()])
    const rows = [...keys].map((key) => (!prev.has(key) || !next.has(key) ? [{ changed: literal(true), a, b }] : compare(state, prev.get(key)!, next.get(key)!, depth + 1)))
    return rows.some((row) => row === undefined) ? undefined : rows.flatMap((row) => row!)
  }
  return [{ changed: calc("!", calc("same", a, b)), a, b }]
}

interface Pair {
  readonly state: RunState
  readonly original: Value
  readonly replay: Value
  readonly actions: readonly Value[]
}

const scalarPairs = async (fiber: Fiber, call: Call, seed: RunState, current: Value, reducer: FnValue) => {
  const { rt } = fiber
  const param = reducer.node.parameters[1]
  const issues = new Set<string>()
  const pairs: Pair[] = []
  const orders = async (initial: RunState, first: Value, second: Value) => {
    const input = fork(initial)
    input.events = []
    return await chain(
      await invoke(rt, input, call.frame, call.node, reducer, [current, first]),
      async (state, value) => await invoke(rt, state, call.frame, call.node, reducer, [value, second])
    )
  }
  const actions = await parameterShapes(rt, seed, param, "first action")
  if (!actions) issues.add("The declared action type is unresolved or exceeds the record domain.")
  let count = 0
  for (const a of actions ?? []) {
    const next = await parameterShapes(rt, a.state, param, "second action")
    if (!next) issues.add("The second action could not be lowered.")
    // Explore distinct alternatives of a discriminated union before same-variant pairs.
    for (const b of [...(next ?? [])].reverse()) {
      if (++count > MAX_SHAPES) {
        issues.add("The optimistic reducer exceeded the action-pair budget.")
        return { issues, pairs }
      }
      for (const left of await orders(b.state, a.value, b.value)) {
        const issue = replayIssue(b.state, left.state)
        if (issue || left.kind !== "done") {
          issues.add(issue ?? "The reducer did not return a state in the first order.")
          continue
        }
        // Retain allocated return values and path conditions while restoring
        // the entering lexical store. The reducer cannot mutate its inputs.
        const input = fork(b.state)
        input.choices = new Map(left.state.choices)
        input.nextId = left.state.nextId
        input.heap = new Map(left.state.heap)
        for (const right of await orders(input, b.value, a.value)) {
          const gap = replayIssue(input, right.state)
          if (gap || right.kind !== "done") {
            issues.add(gap ?? "The reducer did not return a state in the reverse order.")
            continue
          }
          pairs.push({ state: right.state, original: left.value, replay: right.value, actions: [a.value, b.value] })
        }
      }
    }
  }
  return { issues, pairs }
}

const renderWitness = (state: RunState, v: Value, assignments: ReadonlyMap<string, Value>, depth = 0): string => {
  const x = replayValue(v, assignments)
  if (x.kind === "literal") {
    if (typeof x.value === "number" && Object.is(x.value, -0)) return "-0"
    return typeof x.value === "string" ? JSON.stringify(x.value) : String(x.value)
  }
  if (x.kind === "heap" && depth < 4)
    return (
      "{" +
      objectFields(state, x.id)
        .map(([k, val]) => k + "=" + renderWitness(state, val, assignments, depth + 1))
        .join(", ") +
      "}"
    )
  return describeValue(x)
}

const objectFields = (state: RunState, id: string) =>
  [...state.heap].flatMap(([address, v]) => {
    const [p, k] = JSON.parse(address) as [string, string]
    return p === id ? [[k, v] as const] : []
  })

const checkCall = async (fiber: Fiber, call: Call, reducer: FnValue, e: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const { rt } = fiber
  const name = rt.component.name
  const current = concrete(call.args[0] ?? literal(undefined))
  const base = fork(fiber.state)
  base.phase = "updater"
  const param = reducer.node.parameters[0]
  const checker = rt.program.checker
  const type = param && (await checker.getTypeAtLocation(param.name))
  const row = type && (await checker.isArrayType(type)) ? await type.getNumberIndexType() : undefined
  const issues = new Set<string>()
  let pairs: Pair[]
  if (param && row) {
    const projected = await projectRows(rt, call, base, reducer, param, row)
    pairs = projected.pairs.map((r) => ({ ...r, actions: [r.action] }))
    for (const issue of projected.issues) issues.add(issue)
  } else if (knownArray(base, current) !== undefined || (current.kind === "atom" && current.type === "unknown")) {
    e.incomplete(OPT, call.node, name, "The optimistic state type does not determine the row or scalar domain.")
    return
  } else {
    const result = await scalarPairs(fiber, call, base, current, reducer)
    pairs = result.pairs
    for (const issue of result.issues) issues.add(issue)
  }
  const detail = row
    ? "A surviving row has the same projected fields at every valid array position for the same action, assuming dense arrays of declared plain records."
    : "Two declared independent actions give the same result in either order at the rendered base state."
  let checked = 0
  for (const pair of pairs) {
    const { state, original, replay, actions } = pair
    const targets = compare(state, original, replay)
    if (!targets) {
      issues.add("The result exceeds the structural comparison depth.")
      continue
    }
    if (!targets.length) {
      checked++
      e.safe(OPT, call.node, name, "static-ir-proved", detail)
    }
    for (const test of targets) {
      const result = await decide(rt, opts, OPT, state, test.changed, e.receipts)
      if (result.status === "infeasible") continue
      if (result.status === "inconclusive") {
        issues.add(result.reason)
        continue
      }
      if (result.status === "safe") {
        checked++
        e.safe(OPT, call.node, name, result.level, detail)
      } else if (result.status === "violation") {
        const format = (v: Value) => renderWitness(state, v, result.assignments)
        const text = row
          ? "Reapplying " + format(actions[0]!) + " to the same row after a list edit changes its projected value from " + format(test.a) + " to " + format(test.b) + "."
          : "Applying " + actions.map(format).join(" then ") + " produces " + format(test.a) + ", whereas reversing the order produces " + format(test.b) + "."
        e.violation(OPT, call.node, name, result.level, {
          message: row
            ? "Rebasing an optimistic edit after a position change can update a different record."
            : "The optimistic reducer is order-sensitive for two independent actions at this base state.",
          counterexample: withInputs(text.slice(0, -1), result.witness),
        })
        return
      }
    }
  }
  if (!checked && !issues.size) issues.add("No jointly reachable pair of optimistic executions was established.")
  for (const issue of issues) e.incomplete(OPT, call.node, name, issue)
}

export const checkOptimistic = async (fiber: Fiber, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  for (const call of calls(fiber.renderEvents)) {
    if (apiName(call.target) !== "react:useOptimistic") continue
    const reducer = concrete(call.args[1] ?? literal(undefined))
    if (reducer.kind !== "function") evidence.incomplete(OPT, call.node, fiber.rt.component.name, "The optimistic reducer body is unresolved.")
    else await checkCall(fiber, call, reducer, evidence, opts)
  }
}
