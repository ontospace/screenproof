import type { Binary, RunState, RuntimeEvent, Value } from "./model"

type Load = Extract<RuntimeEvent, { kind: "read" }>

// Empty ref loads have per-read provenance even when every cell holds
// JS null. A use can then be followed across local assignments and forks.
export const sampleRef = (state: RunState, value: Value): Value =>
  state.events && state.phase === "render" && value.kind === "literal" && value.value == null ? { ...value, refSample: true } : value

export const testPresence = (state: RunState, value: Value): void => {
  if (!state.events || value.kind !== "literal" || !value.refSample) return
  // Forks share individual events. Replace the entry on this path only.
  for (let i = state.events.length - 1; i >= 0; i--) {
    const event = state.events[i]!
    if (event.kind !== "read" || event.value !== value) continue
    state.events[i] = { ...event, presence: true }
    return
  }
}

export const equalityUse = (state: RunState, op: Binary, left: Value, right: Value): void => {
  if (op !== "===" && op !== "!==" && op !== "==" && op !== "!=") return
  if (left.kind !== "literal" || right.kind !== "literal" || left.value != null || right.value != null) return
  if ((op === "===" || op === "!==") && left.value !== right.value) return
  if (!right.refSample) testPresence(state, left)
  if (!left.refSample) testPresence(state, right)
}

// A single guard does not excuse a different use of the same alias.
// Calls and writes into the heap can export the sample to another consumer.
export const onlyPresence = (sample: Load, events: readonly RuntimeEvent[]): boolean => {
  const value = sample.value
  if (value.kind !== "literal" || !value.refSample) return false
  let tested = sample.presence === true
  for (const event of events) {
    if (event === sample) continue
    if (event.kind === "read" && event.value === value) {
      if (!event.presence) return false
      tested = true
    }
    if (event.kind === "write" && event.value === value && event.address.startsWith("[")) return false
    if (event.kind === "call" && (event.target === value || event.args.includes(value))) return false
  }
  return tested
}
