import type { TsNode } from "../ast-utils"
import { invoke } from "./calls"
import { atom, chain, done, fork, fresh, opaque, UNDEFINED, type Frame, type Outcome, type RunState, type Runtime, type Settlement, type Value } from "./model"

type PromiseValue = Extract<Value, { kind: "promise" }>

export const settle = (s: RunState, id: string, outcome: Settlement): void => {
  s.localPromises = new Set(s.localPromises).add(id)
  if (outcome.kind === "fulfilled" && outcome.value.kind === "promise") {
    const borrowed = outcome.value
    const inherited = s.settled.get(borrowed.id)
    if (inherited !== undefined) s.settled.set(id, inherited)
    else if (borrowed.pending !== true) s.settled.set(id, { kind: borrowed.rejected === true ? "rejected" : "fulfilled", value: borrowed.result })
    else s.settled.set(id, { kind: "fulfilled", value: borrowed })
    return
  }
  s.settled.set(id, outcome)
}

export const readSettlement = (s: RunState, value: PromiseValue): Settlement | undefined => {
  let actual = s.settled.get(value.id)
  const seen = new Set([value.id])
  while (actual?.kind === "fulfilled" && actual.value.kind === "promise" && actual.value.pending === true) {
    if (seen.has(actual.value.id)) return undefined
    seen.add(actual.value.id)
    actual = s.settled.get(actual.value.id)
  }
  return actual
}

export const promiseReady = (s: RunState, id: string): boolean => readSettlement(s, { kind: "promise", id, result: UNDEFINED, pending: true }) !== undefined

export const promisePossibilities = (s: RunState, n: TsNode, value: Value): readonly Outcome<Settlement>[] => {
  if (value.kind === "promise") {
    const settled = readSettlement(s, value)
    if (settled !== undefined) return done(s, settled)
    if (value.pending === true) return []
    if (value.response) {
      const result: Settlement = { kind: value.rejected === true ? "rejected" : "fulfilled", value: value.result }
      s.settled.set(value.id, result)
      return done(s, result)
    }
    if (value.rejected === true) return done(s, { kind: "rejected", value: value.result })
    if (value.resource === undefined) return done(s, { kind: "fulfilled", value: value.result })
    const failed = fork(s)
    const good: Settlement = { kind: "fulfilled", value: value.result }
    const bad: Settlement = { kind: "rejected", value: atom(fresh(failed, "reject"), "fetch rejection", "input") }
    s.settled.set(value.id, good)
    failed.settled.set(value.id, bad)
    return [...done(s, good), ...done(failed, bad)]
  }
  if (value.kind === "atom") {
    // A modeled external thenable can fulfill or reject once. Share its outcome across subscribers.
    const existing = s.settled.get(value.id)
    if (existing !== undefined) return done(s, existing)
    const failed = fork(s)
    const success: Settlement = { kind: "fulfilled", value: atom(fresh(s, "fulfill"), `${value.label} fulfillment`, "input") }
    const failure: Settlement = { kind: "rejected", value: atom(fresh(failed, "reject"), `${value.label} rejection`, "input") }
    s.settled.set(value.id, success)
    failed.settled.set(value.id, failure)
    return [...done(s, success), ...done(failed, failure)]
  }
  if (value.kind === "calc") return done(s, { kind: "fulfilled", value: opaque(s, n, "thenable resolution") })
  return done(s, { kind: "fulfilled", value })
}

const asSettlement = (out: Outcome<Value>, inherited?: Settlement): Settlement | undefined => {
  if (out.kind === "await") return undefined
  if (out.kind === "throw") return { kind: "rejected", value: out.value }
  return inherited ?? { kind: "fulfilled", value: out.value }
}

// An already resolved local promise queues a microtask. Only a pending
// external result gives the scheduler an independent completion time.
export const delayedInput = (s: RunState, value: Value) => {
  if (value.kind === "promise" && value.response && !s.settled.has(value.id)) return { external: value.id, response: value.response }
  if ((value.kind === "atom" || (value.kind === "promise" && value.resource !== undefined)) && !s.settled.has(value.id))
    return { external: value.id, ...(value.kind === "promise" && value.resource !== undefined ? { network: value.resource } : {}) }
  return {}
}

export const addThen = (rt: Runtime, s: RunState, f: Frame, at: TsNode, name: "then" | "catch" | "finally", recv: Value, args: readonly Value[]): readonly Outcome<Value>[] => {
  const id = fresh(s, "chained promise")
  const waitsFor = recv.kind === "promise" && recv.pending === true ? recv.id : undefined
  s.deferred.push({
    node: at,
    description: name,
    ...delayedInput(s, recv),
    causal: true,
    ...(s.effectOwner !== undefined ? { owner: s.effectOwner } : {}),
    ...(s.transitionOrigin === undefined ? {} : { transitionOrigin: s.transitionOrigin }),
    ...(waitsFor !== undefined ? { waitsFor } : {}),
    run: async (state) =>
      await chain(promisePossibilities(state, at, recv), async (a, resolution) => {
        const callback = name === "finally" ? args[0] : resolution.kind === "fulfilled" ? (name === "then" ? args[0] : undefined) : name === "then" ? args[1] : args[0]
        if (callback === undefined || callback.kind === "literal") {
          settle(a, id, resolution)
          return done(a, UNDEFINED)
        }
        return (await invoke(rt, a, f, at, callback, name === "finally" ? [] : [resolution.value], true)).flatMap((produced) => {
          const result = asSettlement(produced, name === "finally" ? resolution : undefined)
          if (result === undefined) return [produced]
          settle(produced.state, id, result)
          return done(produced.state, UNDEFINED)
        })
      }),
  })
  return done(s, { kind: "promise", id, result: opaque(s, at, "chained promise value"), pending: true })
}
