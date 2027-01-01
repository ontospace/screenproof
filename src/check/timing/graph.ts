import { complement, delay, extrapolate, hasUnboundedDelay, intersect, inverseDelay, reset, subtract, zeroZone, zoneKey, type ExactZone } from "./exact-zone"
import type { ClockTest, LocationModel, TimingModel, TransitionModel } from "./model"

export interface ZoneEdge {
  readonly from: ZoneState
  readonly to: ZoneState
  readonly transition: string
  readonly progress: boolean
}

export interface ZoneState {
  readonly id: string
  readonly location: LocationModel
  readonly bits: bigint
  readonly zone: ExactZone
  readonly parent?: ZoneEdge
  readonly edges: ZoneEdge[]
  readonly canStall: boolean
  blocked: boolean
}

export interface ZoneGraph {
  readonly states: readonly ZoneState[]
  readonly cap?: "zones" | "diagonal splits" | "deadlock coverage"
  readonly invalidInitial?: boolean
}

const applyTests = (zone: ExactZone, tests: readonly ClockTest[], bits: bigint): ExactZone | undefined => {
  let current: ExactZone | undefined = zone
  for (const test of tests) {
    if (test.bit !== undefined) {
      if ((bits & test.bit) === 0n) return undefined
    } else {
      current = intersect(current, test.bound)
      if (current === undefined) return undefined
    }
  }
  return current
}

const elapse = (zone: ExactZone, location: LocationModel, bits: bigint): ExactZone => (location.urgent ? zone : applyTests(delay(zone), location.invariants, bits)!)

/** A valuation is blocked when no successor can be enabled now or after any legal delay.
 * Future enabling sets include destination invariants pulled back through clock resets.
 */
export const findBlocked = (state: ZoneState, maxZones: number, zone = state.zone): ExactZone | "cap" | undefined => {
  const { location, bits } = state
  let remainder = [zone]
  for (const transition of location.outgoing) {
    const enabled = applyTests(zone, transition.tests, bits)
    if (enabled === undefined) continue
    const canMove = location.urgent ? enabled : inverseDelay(enabled)
    const parts: ExactZone[] = []
    for (const part of remainder) {
      for (const uncovered of subtract(part, canMove)) parts.push(uncovered)
      if (parts.length > maxZones) return "cap"
    }
    if (parts.length === 0) return undefined
    remainder = parts
  }
  return remainder[0]
}

interface Partition {
  readonly zone: ExactZone
  readonly bits: bigint
}

const splitUpdates = (enabled: ExactZone, transition: TransitionModel, bits: bigint, maxZones: number): Partition[] | undefined => {
  let partitions: Partition[] = [{ zone: enabled, bits }]
  for (const { bit, bound } of transition.updates) {
    const pieces: Partition[] = []
    for (const part of partitions) {
      const yes = intersect(part.zone, bound)
      if (yes !== undefined) pieces.push({ zone: yes, bits: part.bits | bit })
      const no = intersect(part.zone, complement(bound))
      if (no !== undefined) pieces.push({ zone: no, bits: part.bits & ~bit })
      if (pieces.length > maxZones) return undefined
    }
    partitions = pieces
  }
  return partitions
}

export const exploreTiming = (model: TimingModel, maxZones: number, measureProgress: boolean): ZoneGraph => {
  const states: ZoneState[] = []
  let cap: ZoneGraph["cap"]
  const maxima = measureProgress ? [...model.maxima, model.progressPeriod] : model.maxima
  const observer = model.maxima.length
  const initial = applyTests(zeroZone(maxima.length), model.initial.invariants, model.initialBits)
  if (initial === undefined) return { states, invalidInitial: true }
  if (maxZones === 0) return { states, cap: "zones" }

  const locations = new Map<LocationModel, Map<string, ZoneState>>()
  const addState = (
    location: LocationModel,
    bits: bigint,
    entered: ExactZone,
    arrival?: { readonly from: ZoneState; readonly transition: string; readonly progress: boolean }
  ): ZoneState | undefined => {
    const zone = extrapolate(elapse(entered, location, bits), maxima)
    let byZone = locations.get(location)
    if (byZone === undefined) {
      byZone = new Map()
      locations.set(location, byZone)
    }
    const key = `${bits}|${zoneKey(zone)}`
    const existing = byZone.get(key)
    if (existing !== undefined) {
      if (arrival !== undefined) arrival.from.edges.push({ ...arrival, to: existing })
      return existing
    }
    if (states.length >= maxZones) return undefined
    const state: ZoneState = {
      id: String(states.length),
      location,
      bits,
      zone,
      edges: [],
      blocked: false,
      canStall: !location.urgent && hasUnboundedDelay(zone),
    }
    const edge = arrival === undefined ? undefined : { ...arrival, to: state }
    const result = Object.assign(state, { parent: edge })
    if (edge !== undefined) edge.from.edges.push(edge)
    states.push(result)
    byZone.set(key, result)
    return result
  }

  addState(model.initial, model.initialBits, initial)
  for (const current of states) {
    const blocked = findBlocked(current, maxZones)
    if (blocked === "cap") cap ??= "deadlock coverage"
    else current.blocked = blocked !== undefined

    for (const transition of current.location.outgoing) {
      const enabled = applyTests(current.zone, transition.tests, current.bits)
      if (enabled === undefined) continue
      const partitions = splitUpdates(enabled, transition, current.bits, maxZones)
      if (partitions === undefined) {
        cap ??= "diagonal splits"
        continue
      }

      for (const { zone, bits } of partitions) {
        const arrival = { from: current, transition: transition.id }
        if (addState(transition.target, bits, reset(zone, transition.resets), { ...arrival, progress: false }) === undefined) cap ??= "zones"

        if (!measureProgress) continue
        // An elapsed period can be recorded on any discrete edge. Any divergent run
        // with infinitely many edges can record infinitely many such periods.
        const progressed = intersect(zone, { i: 0, j: observer, strict: false, value: -model.progressPeriod })
        if (progressed === undefined) continue
        const resets = new Set([...transition.resets, observer])
        if (addState(transition.target, bits, reset(progressed, resets), { ...arrival, progress: true }) === undefined) cap ??= "zones"
      }
    }
  }

  return { states, ...(cap !== undefined ? { cap } : {}) }
}

/** Replay a reported prefix with exact bounds and without region extrapolation. */
export const replayTimingPath = (end: ZoneState, model: TimingModel, suffix: readonly ZoneEdge[] = []): ExactZone | undefined => {
  const edges: ZoneEdge[] = []
  for (let previous = end.parent; previous !== undefined; previous = previous.from.parent) edges.push(previous)
  const size = end.zone.size
  const initial = applyTests(zeroZone(size), model.initial.invariants, model.initialBits)
  if (initial === undefined) return undefined
  let live = elapse(initial, model.initial, model.initialBits)
  for (const edge of [...edges.reverse(), ...suffix]) {
    const transition = edge.from.location.outgoing.find((candidate) => candidate.id === edge.transition)!
    const checks = transition.updates.map(({ bit, bound }) => ({ bound: (bit & edge.to.bits) !== 0n ? bound : complement(bound) }))
    const resets = new Set(transition.resets)
    if (edge.progress) {
      const observer = size - 1
      checks.push({ bound: { i: 0, j: observer, strict: false, value: -model.progressPeriod } })
      resets.add(observer)
    }
    const enabled = applyTests(live, [...transition.tests, ...checks], edge.from.bits)
    if (enabled === undefined) return undefined
    live = elapse(reset(enabled, resets), edge.to.location, edge.to.bits)
  }
  return live
}
