import type * as TS from "../../../lang/ts"
import { invoke } from "../../react/calls"
import { api, atom, chain, done, fork, fresh, gap, literal, UNDEFINED, type FnValue, type RunState, type Runtime, type Value } from "../../react/model"
import { calc, concrete, valueKey } from "../../react/values"
import { MAX_SHAPES, propShapes, type Shape } from "./record-shapes"
import type { calls } from "./runtime"

type Call = ReturnType<typeof calls>[number]
export interface Projection {
  readonly state: RunState
  readonly original: Value
  readonly replay: Value
  readonly action: Value
}
export interface ReplayPairs {
  readonly issues: Set<string>
  readonly pairs: Projection[]
}

const rowFields = (state: RunState, v: Value) => {
  const fields = new Map<string, Value>()
  if (v.kind === "heap")
    for (const [address, field] of state.heap) {
      const [id, key] = JSON.parse(address) as [string, string]
      if (id === v.id) fields.set(key, field)
    }
  return fields
}

const preserve = (state: RunState, a: Value, b: Value): boolean => {
  if (a.kind === "heap" && b.kind === "heap") {
    const oldFields = rowFields(state, a),
      newFields = rowFields(state, b)
    return oldFields.size === newFields.size && [...oldFields].every(([k, x]) => newFields.has(k) && preserve(state, x, newFields.get(k)!))
  }
  if (a.kind === "heap" || b.kind === "heap") return false
  const test = calc("same", a, b)
  if (test.kind === "literal") return !!test.value
  state.choices.set(valueKey(test), { test, positive: true })
  return true
}

// Map is pointwise for a pure callback. Quantify over an arbitrary surviving
// row and arbitrary valid before/after positions. No other row can influence
// the result unless the callback reads the array, or a prior call writes.
// Those cases need more than this projection.
const pointwise = (rt: Runtime, side: string, row: Value): { rt: Runtime; input: Value } => {
  const input = atom("optimistic-list:" + side, side + " list", "input", "object")
  const index = atom("optimistic-position:" + side, side + " position", "index", "number")
  const last = atom("optimistic-last:" + side, side + " last position", "index", "number")
  const adapter: Runtime["adapter"] = {
    ...rt.adapter,
    member(runtime, s, target, key, node) {
      if (target.kind !== "atom" || target.id !== input.id) return rt.adapter?.member?.(runtime, s, target, key, node)
      if (key === "map") return api("host:map-projection", input)
      if (key === "length") {
        const test = calc("<=", index, last)
        s.choices.set(valueKey(test), { test, positive: true })
        return calc("+", last, literal(1))
      }
      gap(s, node, "An optimistic update reads another row or an unsupported array property.")
      return UNDEFINED
    },
    iterate(s, target, node) {
      if (target.kind === "atom" && target.id === input.id) {
        gap(s, node, "The reducer iterates the whole input, so a pointwise map is insufficient.")
        return []
      }
      return rt.adapter?.iterate?.(s, target, node)
    },
    async call(runtime, s, frame, node, target, args) {
      if (target.kind !== "api" || target.name !== "host:map-projection" || target.receiver !== input) return await rt.adapter?.call?.(runtime, s, frame, node, target, args)
      if (args.length !== 1 || args[0]?.kind !== "function") {
        gap(s, node, "Expected a source callback without a custom map receiver.")
        return done(s, UNDEFINED)
      }
      return await chain(await invoke(runtime, s, frame, node, args[0], [row, index, input]), async (computed, output) =>
        done<Value>(computed, { kind: "list", id: fresh(computed, "projection"), site: input.id, trials: [{ item: row, index, output, choices: [...computed.choices.values()] }] })
      )
    },
  }
  return { rt: { ...rt, adapter }, input }
}

export const replayIssue = (prior: RunState, state: RunState): string | undefined => {
  const problem = [...state.gaps].find(([id]) => !prior.gaps.has(id))
  if (problem) return problem[1].reason
  if (
    state.events?.some((e) => e.kind === "write" && (e.address.startsWith("[") || prior.env.has(e.address))) ||
    state.updates.length !== prior.updates.length ||
    state.deferred.length !== prior.deferred.length
  )
    return "The reducer changes state outside its returned value."
  for (const [k, v] of prior.env) if (state.env.get(k) !== v) return "A captured binding changed during the reducer."
  return undefined
}

export const parameterShapes = async (rt: Runtime, seed: RunState, param: TS.ParameterDeclaration | undefined, name: string): Promise<Shape[] | undefined> =>
  param ? await propShapes(rt, seed, await rt.program.checker.getTypeAtLocation(param.name), param, name, 0) : [{ state: seed, value: UNDEFINED }]

export const projectRows = async (rt: Runtime, call: Call, seed: RunState, reducer: FnValue, param: TS.ParameterDeclaration, rowType: TS.Type): Promise<ReplayPairs> => {
  const issues = new Set<string>()
  const pairs: Projection[] = []
  let count = 0
  const shapes = async (state: RunState, side: string) => await propShapes(rt, state, rowType, param, side + " row", 0)
  const begin = (state: RunState) => {
    const s = fork(state)
    s.events = []
    return s
  }
  const evaluate = async (state: RunState, row: Value, action: Value, side: string) => {
    const point = pointwise(rt, side, row)
    return (await invoke(point.rt, begin(state), call.frame, call.node, reducer, [point.input, action])).flatMap((out) => {
      const issue = replayIssue(state, out.state)
      if (issue) {
        issues.add(issue)
        return []
      }
      const value = out.kind === "done" ? concrete(out.value) : undefined
      if (value?.kind !== "list" || point.input.kind !== "atom" || value.site !== point.input.id || value.trials.length !== 1) {
        issues.add("A reachable update does not return a pointwise projection of the input list.")
        return []
      }
      return [{ state: out.state, output: value.trials[0]!.output }]
    })
  }
  const oldRows = await shapes(seed, "original")
  if (!oldRows) issues.add("The declared row type is unresolved or exceeds the record domain.")
  for (const old of oldRows ?? []) {
    const newRows = await shapes(old.state, "replayed")
    if (!newRows) issues.add("The second row projection exceeds the record domain.")
    for (const next of newRows ?? []) {
      if (!preserve(next.state, old.value, next.value)) continue
      const actions = await parameterShapes(rt, next.state, reducer.node.parameters[1], "action")
      if (!actions) issues.add("The optimistic action type is unresolved or outside the record domain.")
      for (const action of actions ?? []) {
        if (++count > MAX_SHAPES) {
          issues.add("The optimistic reducer exceeded the shape-pair budget.")
          return { issues, pairs }
        }
        for (const before of await evaluate(action.state, old.value, action.value, "original")) {
          for (const after of await evaluate(before.state, next.value, action.value, "replayed")) {
            pairs.push({ state: after.state, original: before.output, replay: after.output, action: action.value })
          }
        }
      }
    }
  }
  return { issues, pairs }
}
