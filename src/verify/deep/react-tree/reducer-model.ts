import { reducerInvariant } from "./reducer-invariant"
import { decideKernel } from "../../kernel-decision"
import { ProjectionValues } from "./projection-values"
import type { TsNode } from "../../ast-utils"
import { invoke } from "../../react/calls"
import { describeValue, fork, literal, type RunState, type Runtime, type Value } from "../../react/model"
import { calc, concrete, knownSame } from "../../react/values"
import { replayValue } from "../../react/scalar-domains"
import { decide, ruleId, type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { symbolicArgs } from "./runtime"

const REDUCER = "react-reducer-inplace-mutation-bailout"
const ACTION_DEPTH = 8

export const reachableHeap = (state: RunState, roots: readonly Value[]): ReadonlySet<string> => {
  const ids = new Set<string>()
  const touch = (value: Value) => {
    const v = concrete(value)
    if (v.kind === "heap") ids.add(v.id)
  }
  roots.forEach(touch)
  for (let prior = -1; prior < ids.size;) {
    prior = ids.size
    for (const [address, value] of state.heap) {
      const [id] = JSON.parse(address) as [string, string]
      if (ids.has(id)) touch(value)
    }
  }
  return ids
}

type Write = { readonly address: string; readonly value: Value }
const mutations = (initial: RunState, after: RunState, root: Value): Write[] => {
  const reachable = reachableHeap(initial, [root])
  return (after.events ?? []).slice(initial.events?.length ?? 0).flatMap((event) => {
    if (event.kind !== "write" || !event.address.startsWith("[")) return []
    const [receiver] = JSON.parse(event.address) as [string, string]
    return reachable.has(receiver) ? [{ address: event.address, value: event.value }] : []
  })
}

const projection = (input: Value, returned: Value, initial: RunState, writes: readonly Write[], shape?: { signature: string; result: string }): string => {
  const labels = new ProjectionValues()
  const addresses = new Map<string, number>()
  const memory: string[] = []
  let result = "prior"
  for (const { address, value } of writes) {
    let id = addresses.get(address)
    if (id === undefined) {
      id = addresses.size
      addresses.set(address, id)
      const before = initial.heap.get(address)
      memory.push(id + " := " + (before === undefined ? "Absent" : "Own(" + labels.token(before) + ")"))
    }
    result = "EditStep(" + result + ", WriteCell(" + id + ", Own(" + labels.token(value) + ")))"
  }
  const root = labels.slot(input),
    ret = labels.slot(returned)
  const declarations = "var prior: map<nat,HeapEntry> := map[" + memory.join(", ") + "]; var updated := " + result + "; "
  // Materialize each projection so that the solver can instantiate the
  // extensionality axiom with an address in the write set.
  const cells = [...addresses.values()].map((id) => "prior[" + id + "] == updated[" + id + "]")
  if (shape) return declarations + "InductiveExit(" + shape.signature + ", ReducerExit(" + shape.result + ", " + root + ", " + ret + ", prior, updated))"
  const consistent = "StateConsistent(" + root + ", " + ret + ", prior, updated)"
  if (!cells.length) return declarations + consistent
  return declarations + consistent + " && (ShouldBailout(" + root + ", " + ret + ") ==> (" + cells.join(" && ") + "))"
}

export const checkReducer = async (
  rt: Runtime,
  node: TsNode,
  original: RunState,
  target: Value,
  start: Value,
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions,
  updater = false
): Promise<void> => {
  if (target.kind !== "function") {
    evidence.incomplete(REDUCER, node, rt.component.name, "The reducer or updater has no resolved source body.")
    return
  }
  if (!updater) {
    const invariant = reducerInvariant(original, start)
    if (invariant) {
      const { general, exits } = invariant
      const input = fork(general)
      input.phase = "updater"
      input.fuel = 2500
      const params = [start, ...(await symbolicArgs(rt, target, "arbitrary action")).slice(1)]
      const branches = await invoke(rt, input, rt.global, node, target, params)
      const steps = branches.flatMap((branch) => {
        if (branch.kind !== "done") return []
        const shape = exits(branch.state, branch.value)
        if (!shape) return []
        return ["(" + projection(start, branch.value, general, mutations(general, branch.state, start), shape) + ")"]
      })
      // Cover all exits, even infeasible ones. Failure of this strengthened
      // lemma never yields a counterexample on its own.
      if (steps.length && steps.length === branches.length && (await decide(rt, opts, REDUCER, original, literal(true), evidence.receipts)).status === "violation") {
        const result = await decideKernel({
          kernelId: "react/UpdateQueue",
          ruleId: ruleId(REDUCER),
          source: node.getText() + "\n" + target.node.getText(),
          proposition: steps.join(" && "),
          ...(opts.cache ? { cache: opts.cache } : {}),
          ...(opts.signal ? { signal: opts.signal } : {}),
          ...(opts.z3Path ? { z3Path: opts.z3Path } : {}),
          ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
        })
        if (result.status === "holds") {
          evidence.receipts.push(result.receipt)
          evidence.safe(
            REDUCER,
            node,
            rt.component.name,
            "smt-proved",
            "Induction over arbitrary action prefixes preserves the state shape and the input heap whenever React bails out (" + steps.length + " exits)."
          )
          return
        }
      }
    }
  }
  let budget = 128
  const visit = async (initial: RunState, input: Value, depth: number): Promise<void> => {
    if (evidence.refuted(REDUCER, node, rt.component.name)) return
    if (budget-- <= 0) {
      evidence.incomplete(REDUCER, node, rt.component.name, "Reducer exploration reached its 128 transition bound.")
      return
    }
    const s = fork(initial)
    s.phase = "updater"
    s.fuel = 2500
    const args = updater ? [input] : [input, ...(await symbolicArgs(rt, target, `action ${depth + 1}`)).slice(1)]
    for (const output of await invoke(rt, s, rt.global, node, target, args)) {
      const gap = [...output.state.gaps].find(([key]) => !initial.gaps.has(key))
      if (output.kind !== "done" || gap !== undefined || output.value.kind === "promise") {
        evidence.incomplete(REDUCER, node, rt.component.name, gap?.[1].reason ?? "The reducer did not return a synchronous next state.")
        continue
      }
      const writes = mutations(initial, output.state, input)
      const final = new Map(writes.map((w) => [w.address, w.value]))
      const checks = [...final].map(([address, after]) => {
        const before = initial.heap.get(address)
        const changed = before === undefined ? literal(true) : calc("!", calc("same", before, after))
        return { address, before, after, changed }
      })
      const same = calc("same", input, output.value)
      const describe = (inputs: string, assignments: ReadonlyMap<string, Value> = new Map()) => {
        const write = checks.find((row) => {
          const value = replayValue(row.changed, assignments)
          return value.kind === "literal" && value.value === true
        })
        const change = write
          ? (write.before === undefined ? "absent" : describeValue(replayValue(write.before, assignments))) + " -> " + describeValue(replayValue(write.after, assignments))
          : "the state heap"
        return {
          message: "The reducer mutates reachable state and returns the same identity, making React bail out of rendering.",
          counterexample: withInputs(`Action ${depth + 1} writes ${change} then returns ${describeValue(output.value)}. Object.is(oldState, nextState) is true`, inputs),
        }
      }
      const detail = `For each reachable prefix of up to ${updater ? 1 : ACTION_DEPTH} actions, returning the same identity preserves the input heap after the ordered edits.`
      if (same.kind === "literal" && (same.value === false || checks.every((row) => row.changed.kind === "literal"))) {
        await evidence.project(rt, opts, REDUCER, node, output.state, "react/UpdateQueue", projection(input, output.value, initial, writes), detail, describe)
      } else {
        const changes = checks.reduce<Value>((prior, row) => calc("or", prior, row.changed), literal(false))
        await evidence.obligation(rt, opts, REDUCER, node, output.state, calc("and", same, changes), detail, describe)
      }
      if (evidence.refuted(REDUCER, node, rt.component.name)) return
      // A same-reference return may still advance a captured counter or a
      // private object used to select a later branch. Skip a stuttering step
      // only if no previously accessible cell was written.
      const changedContext = output.state.events?.slice(initial.events?.length ?? 0).some((e) => e.kind === "write" && (e.address.startsWith("[") || initial.env.has(e.address)))
      if (!updater && depth + 1 < ACTION_DEPTH && (changedContext || knownSame(input, output.value) !== true)) await visit(output.state, output.value, depth + 1)
    }
  }
  await visit(original, start, 0)
}
