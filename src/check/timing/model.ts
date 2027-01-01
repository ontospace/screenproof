import { exactBoundValue, oneTimeUnit, type Difference } from "./exact-zone"
import type { ClockConstraint, TimedAutomaton, TimedLocation, TimingFinding, TimingProperty } from "./types"

export interface ClockTest {
  readonly bound: Difference
  readonly bit?: bigint
}

export interface LocationModel {
  readonly source: TimedLocation
  readonly invariants: readonly ClockTest[]
  readonly urgent: boolean
  readonly outgoing: TransitionModel[]
}

export interface TransitionModel {
  readonly id: string
  readonly target: LocationModel
  readonly tests: readonly ClockTest[]
  readonly resets: ReadonlySet<number>
  readonly updates: readonly { readonly bit: bigint; readonly bound: Difference }[]
}

export interface TimingModel {
  readonly initial: LocationModel
  readonly initialBits: bigint
  readonly clockIndex: ReadonlyMap<string, number>
  readonly maxima: readonly bigint[]
  readonly progressPeriod: bigint
}

export const isUrgentOrCommitted = (loc: TimedLocation): boolean =>
  loc.tags?.includes("urgent") === true || loc.tags?.includes("committed") === true || loc.urgent === true || loc.committed === true

const operators = new Set(["<", "<=", "==", ">=", ">"])
const propertyKinds = new Set(["invariant", "deadline", "af", "liveness", "timerCleanup"])

export const validateTiming = (
  auto: TimedAutomaton,
  properties: readonly TimingProperty[],
  maxZones: number
): { readonly findings: TimingFinding[]; readonly cMax: Readonly<Record<string, number>> } => {
  const findings: TimingFinding[] = []
  const add = (code: TimingFinding["code"], location: string, message: string, propertyId = "structure"): void => {
    findings.push({ severity: "error", code, propertyId, location, message })
  }
  const maxima = new Map<string, number>()

  if (
    auto === null ||
    typeof auto !== "object" ||
    typeof auto.id !== "string" ||
    !Array.isArray(auto.clocks) ||
    !Array.isArray(auto.locations) ||
    !Array.isArray(auto.transitions) ||
    !Array.isArray(properties)
  ) {
    add("invalid-model", auto?.id ?? "timing", "Expected a timed automaton with clocks, locations, transitions, and a property list.")
    return { findings, cMax: {} }
  }
  if (!Number.isSafeInteger(maxZones) || maxZones < 0) add("invalid-model", auto.id, "maxZones must be a nonnegative safe integer.")

  for (const clock of auto.clocks) {
    if (typeof clock !== "string" || clock.length === 0 || maxima.has(clock)) {
      add("invalid-model", auto.id, `Invalid or duplicate clock identifier "${clock}".`)
    } else maxima.set(clock, 0)
  }

  const clockRef = (clock: string, where: string, value = 0, propertyId?: string): void => {
    const previous = maxima.get(clock)
    if (previous === undefined) {
      add("unknown-clock", where, `"${where}" references unknown clock "${clock}".`, propertyId)
    } else if (Number.isFinite(value)) maxima.set(clock, Math.max(previous, Math.abs(value)))
  }

  const constraints = (list: readonly ClockConstraint[] | undefined, where: string): void => {
    if (list === undefined) return
    if (!Array.isArray(list)) {
      add("invalid-model", where, `"${where}" must declare clock constraints in an array.`)
      return
    }
    for (const c of list) {
      if (c === null || typeof c !== "object") {
        add("invalid-model", where, `"${where}" contains a malformed clock constraint.`)
        continue
      }
      clockRef(c.clock, where, c.value)
      if (c.minusClock !== undefined) clockRef(c.minusClock, where, c.value)
      if (!Number.isFinite(c.value) || !operators.has(c.op)) {
        add("invalid-model", where, `"${where}" contains an invalid clock comparison or nonfinite bound.`)
      }
    }
  }
  const clockRefs = (list: readonly string[] | undefined, where: string, propertyId?: string): void => {
    if (list === undefined) return
    if (!Array.isArray(list)) {
      add("invalid-model", where, `"${where}" must declare clock references in an array.`, propertyId)
      return
    }
    for (const clock of list) clockRef(clock, where, 0, propertyId)
  }

  const locations = new Set<string>()
  for (const loc of auto.locations) {
    if (loc === null || typeof loc !== "object") {
      add("invalid-model", auto.id, "Location entries must be objects.")
      continue
    }
    if (locations.has(loc.id) || typeof loc.id !== "string" || loc.id.length === 0) {
      add("invalid-model", loc.id, `Invalid or duplicate location "${loc.id}".`)
    }
    locations.add(loc.id)
    if (loc.tags !== undefined && (!Array.isArray(loc.tags) || loc.tags.some((tag: unknown) => typeof tag !== "string"))) {
      add("invalid-model", loc.id, "Location tags must be an array of strings.")
    }
    constraints(loc.invariants, loc.id)
    clockRefs(loc.activeTimers, loc.id)
  }
  if (!locations.has(auto.initial)) add("invalid-initial", auto.initial, `Initial location "${auto.initial}" does not exist.`)
  const transitions = new Set<string>()
  for (const tx of auto.transitions) {
    if (tx === null || typeof tx !== "object") {
      add("invalid-model", auto.id, "Transition entries must be objects.")
      continue
    }
    if (transitions.has(tx.id) || typeof tx.id !== "string" || tx.id.length === 0) {
      add("invalid-model", tx.id, `Invalid or duplicate transition "${tx.id}".`)
    }
    transitions.add(tx.id)
    if (!locations.has(tx.from) || !locations.has(tx.to)) {
      add("invalid-target", tx.id, `Transition "${tx.id}" references an unknown location.`)
    }
    constraints(tx.guards, tx.id)
    clockRefs(tx.resets, tx.id)
  }
  const propertyIds = new Set<string>()
  for (const prop of properties) {
    if (prop === null || typeof prop !== "object") {
      add("invalid-model", auto.id, "Timing property entries must be objects.")
      continue
    }
    if (typeof prop.id !== "string" || prop.id.length === 0 || propertyIds.has(prop.id)) {
      add("invalid-model", auto.id, `Invalid or duplicate timing property identifier "${prop.id}".`)
    }
    propertyIds.add(prop.id)
    const tag = (value: string): void => {
      if (typeof value !== "string" || value.length === 0) add("invalid-model", auto.id, "Timing property requires a tag or location identifier.", prop.id)
    }
    if (!propertyKinds.has(prop.kind)) add("invalid-model", auto.id, "Unknown timing property kind.", prop.id)
    else if (prop.kind === "deadline") {
      tag(prop.tag)
      clockRef(prop.clock, auto.id, prop.maxValue, prop.id)
      if (!Number.isFinite(prop.maxValue)) add("invalid-model", auto.id, "Deadline bound must be finite.", prop.id)
    } else if (prop.kind === "timerCleanup") {
      tag(prop.cleanupTag)
      if (prop.timerClocks === undefined) add("invalid-model", auto.id, "Timer cleanup requires a timer clock list.", prop.id)
      else clockRefs(prop.timerClocks, auto.id, prop.id)
    } else if (prop.kind === "invariant") {
      tag(prop.forbiddenTag)
    } else {
      tag(prop.targetTag)
      if (prop.kind === "liveness") tag(prop.triggerTag)
    }
  }

  return { findings, cMax: Object.fromEntries(maxima) }
}

const lowerDifference = (constraint: ClockConstraint, clockIndex: ReadonlyMap<string, number>): Difference[] => {
  const value = exactBoundValue(constraint.value)
  const i = clockIndex.get(constraint.clock)!
  const j = constraint.minusClock === undefined ? 0 : clockIndex.get(constraint.minusClock)!
  const forward = { i, j, value, strict: constraint.op === "<" }
  const reverse = { i: j, j: i, value: -value, strict: constraint.op === ">" }
  if (constraint.op === "==") return [forward, reverse]
  return constraint.op === ">=" || constraint.op === ">" ? [reverse] : [forward]
}

/** Replace diagonal tests with discrete bits. Delay leaves the bits unchanged. After a
 * reset each affected test becomes a unary inequality or a comparison of zero to a constant.
 */
export const lowerTiming = (auto: TimedAutomaton, cMax: Readonly<Record<string, number>>): TimingModel => {
  const clockIndex = new Map(auto.clocks.map((name, i) => [name, i + 1]))
  const diagonals = new Map<string, { readonly bit: bigint; readonly bound: Difference }>()
  const lowerTest = (bound: Difference): ClockTest => {
    const { i, j, value, strict } = bound
    if (i === 0 || j === 0 || i === j) return { bound }
    const key = `${i},${j},${strict},${value}`
    let test = diagonals.get(key)
    if (test === undefined) {
      test = { bit: 1n << BigInt(diagonals.size), bound }
      diagonals.set(key, test)
    }
    return test
  }
  let progressPeriod = oneTimeUnit
  const lower = (list: readonly ClockConstraint[]): ClockTest[] =>
    list.flatMap((c) => {
      const magnitude = exactBoundValue(Math.abs(c.value))
      if (magnitude > 0n && magnitude < progressPeriod) progressPeriod = magnitude
      return lowerDifference(c, clockIndex).map(lowerTest)
    })
  const locations = new Map<string, LocationModel>()
  for (const loc of auto.locations) {
    locations.set(loc.id, { source: loc, invariants: lower(loc.invariants ?? []), urgent: isUrgentOrCommitted(loc), outgoing: [] })
  }
  const guards = auto.transitions.map((tx) => lower(tx.guards ?? []))
  let initialBits = 0n
  for (const { bit, bound } of diagonals.values()) {
    if (bound.value > 0n || (bound.value === 0n && !bound.strict)) initialBits |= bit
  }
  for (const [index, tx] of auto.transitions.entries()) {
    const resetClocks = new Set((tx.resets ?? []).map((name) => clockIndex.get(name)!))
    const substituteReset = (bound: Difference): Difference => ({
      ...bound,
      i: resetClocks.has(bound.i) ? 0 : bound.i,
      j: resetClocks.has(bound.j) ? 0 : bound.j,
    })
    const target = locations.get(tx.to)!
    const invariantsBeforeReset = target.invariants.map((test): ClockTest => {
      const bound = substituteReset(test.bound)
      return bound.i === test.bound.i && bound.j === test.bound.j ? test : { bound }
    })
    const updates = [...diagonals.values()].flatMap(({ bit, bound }) => {
      const updated = substituteReset(bound)
      return updated.i === bound.i && updated.j === bound.j ? [] : [{ bit, bound: updated }]
    })
    locations.get(tx.from)!.outgoing.push({ id: tx.id, target, tests: [...guards[index]!, ...invariantsBeforeReset], resets: resetClocks, updates })
  }

  return {
    initial: locations.get(auto.initial)!,
    initialBits,
    clockIndex,
    maxima: [0n, ...auto.clocks.map((name) => exactBoundValue(cMax[name]!))],
    progressPeriod,
  }
}
