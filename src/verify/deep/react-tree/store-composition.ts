import type { RunState, RuntimeEvent, Value } from "../../react/model"
import { concrete, knownSame } from "../../react/values"
import { isCallable } from "./commit-runtime"
import { ProjectionValues } from "./projection-values"
import { setMembershipChanges } from "./host"

export const callbackKind = (v: Value) => {
  const raw = concrete(v)
  if (isCallable(raw)) return "FunctionValue"
  if (raw.kind === "literal") return raw.value === undefined ? "UndefinedValue" : "NonCallable"
  if (raw.kind === "heap" || raw.kind === "promise") return "NonCallable"
  return undefined
}

export type Inventory = ReadonlyMap<string, Value>
/** Replay set edits in source order. The host separately tracks opaque DOM
 * registration handles, so replay each such handle's lifetime at stage cuts.
 * A short-lived local collection cannot keep a listener alive at a cut. */
export const lowerMembershipCycle = (state: RunState, cuts: readonly number[], inventories: readonly Inventory[], cleanups: readonly Value[]): string | undefined => {
  const callbacks = cleanups.map(callbackKind)
  if (callbacks.some((c) => c === undefined)) return undefined
  const names = new ProjectionValues()
  const keys = new Set(inventories.flatMap((s) => [...s.keys()]))
  const original = "{" + [...inventories[0]!.keys()].map((key) => names.id(key)).join(", ") + "}"
  let vars = "var initial: set<nat> := " + original + "; "
  let current = "initial"
  let index = 0
  let first = "initial"
  const push = (key: string, registration: string) => {
    const next = "s" + ++index
    vars += "var " + next + " := RegistrationStep(" + current + ", " + registration + "(" + names.id(key) + ")); "
    current = next
  }
  for (let i = 1; i < cuts.length; i++) {
    const before = inventories[i - 1]!,
      after = inventories[i]!
    for (const step of setMembershipChanges(state, cuts[i - 1]!, cuts[i]!)) if (keys.has(step.key)) push(step.key, step.op === "add" ? "Register" : "Remove")
    for (const key of after.keys()) if (key.startsWith("host/") && !before.has(key)) push(key, "Register")
    for (const key of before.keys()) if (key.startsWith("host/") && !after.has(key)) push(key, "Remove")
    if (i === 2) first = current
  }
  return vars + "TeardownComplete(initial, " + first + ", " + current + ", " + callbacks.join(", ") + ")"
}

export const publications = (events: readonly RuntimeEvent[], addresses: ReadonlySet<string>, listener: Value) => {
  const names = new ProjectionValues()
  const consumer = names.token(listener)
  let dirty = "false"
  let last: Extract<RuntimeEvent, { kind: "write" }> | undefined
  let observed: Extract<RuntimeEvent, { kind: "notification" }> | undefined
  let delivered = false
  let vars = ""
  let count = 0
  for (const event of events) {
    let op: string
    if (event.kind === "write" && addresses.has(event.address) && knownSame(event.before, event.value) !== true) {
      op = "PublishAt(" + names.id("address/" + event.address) + ")"
      last = event
      delivered = false
    } else if (event.kind === "notification") {
      op = "Deliver(" + names.token(event.listener) + ")"
      if (knownSame(event.listener, listener) === true) {
        observed = event
        delivered = true
      }
    } else continue
    const next = "d" + ++count
    vars += "var " + next + " := NotifyStep(" + dirty + ", " + consumer + ", " + op + "); "
    dirty = next
  }
  return {
    last,
    observed,
    delivered,
    clean: vars + "!" + dirty,
    current: (a: Value, b: Value) => vars + "ObservationCurrent(" + dirty + ", " + names.token(a) + ", " + names.token(b) + ")",
  }
}
