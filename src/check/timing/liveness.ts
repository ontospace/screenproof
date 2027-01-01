// AF fails on a finite deadlock, an unbounded delay, or a target-free accepting cycle.
import { computeTarjanSccs } from "../statechart/expand"
import type { ZoneEdge, ZoneState } from "./graph"

interface Trace {
  readonly counterexample: readonly string[]
  readonly counterexampleTransitions: readonly string[]
}

export interface LivenessViolation extends Trace {
  readonly location: string
  readonly message: string
  readonly cycle?: readonly string[]
  readonly cycleTransitions?: readonly string[]
}

const edgePath = (end: ZoneState, previous: (state: ZoneState) => ZoneEdge | undefined): ZoneEdge[] => {
  const path: ZoneEdge[] = []
  let edge = previous(end)
  while (edge !== undefined) {
    path.push(edge)
    edge = previous(edge.from)
  }
  return path.reverse()
}

const locationPath = (start: ZoneState, path: readonly ZoneEdge[]): string[] => [start.location.source.id, ...path.map((edge) => edge.to.location.source.id)]

export const reconstructZonePath = (state: ZoneState, suffix: readonly ZoneEdge[] = []): Trace => {
  const prefix = edgePath(state, (zone) => zone.parent)
  const path = [...prefix, ...suffix]
  return {
    counterexample: locationPath(path[0]?.from ?? state, path),
    counterexampleTransitions: path.map((edge) => edge.transition),
  }
}

const reachable = (
  start: ZoneState,
  allows: (zone: ZoneState) => boolean
): {
  readonly states: ZoneState[]
  readonly previous: ReadonlyMap<ZoneState, ZoneEdge | undefined>
} => {
  const states = [start]
  const previous = new Map<ZoneState, ZoneEdge | undefined>([[start, undefined]])
  for (const state of states) {
    for (const edge of state.edges) {
      if (previous.has(edge.to) || !allows(edge.to)) continue
      previous.set(edge.to, edge)
      states.push(edge.to)
    }
  }
  return { states, previous }
}

interface LivenessResult {
  readonly violation?: LivenessViolation
  readonly replay?: { readonly state: ZoneState; readonly suffix: readonly ZoneEdge[]; readonly reason: "stall" | "blocked" | "cycle" }
  readonly zenoOnly?: LivenessViolation
  readonly zenoExcluded: number
}

/** Find a reachable zone from which every abstract continuation remains outside the target. */
const withoutRouteToTarget = (states: readonly ZoneState[], target: (state: ZoneState) => boolean): ZoneState | undefined => {
  const reverse = new Map<ZoneState, ZoneState[]>()
  const route = new Set<ZoneState>()
  for (const state of states) {
    for (const edge of state.edges) {
      if (target(edge.to)) route.add(state)
      else {
        const predecessors = reverse.get(edge.to)
        if (predecessors === undefined) reverse.set(edge.to, [state])
        else predecessors.push(state)
      }
    }
  }
  for (const state of route) {
    for (const previous of reverse.get(state) ?? []) route.add(previous)
  }
  return states.find((state) => !route.has(state))
}

export const findTimedLivenessViolation = (start: ZoneState, target: (state: ZoneState) => boolean): LivenessResult => {
  if (target(start)) return { zenoExcluded: 0 }
  const { states, previous } = reachable(start, (state) => !target(state))
  for (const state of states) {
    if (!state.blocked && !state.canStall) continue
    const location = state.location.source.id
    const suffix = edgePath(state, (zone) => previous.get(zone))
    return {
      zenoExcluded: 0,
      replay: { state, suffix, reason: state.canStall ? "stall" : "blocked" },
      violation: {
        location,
        message: state.canStall
          ? `Reachable non-target location "${location}" admits an unbounded delay.`
          : `Reachable finite timed deadlock or terminal location "${location}" never satisfies target.`,
        ...reconstructZonePath(start, suffix),
      },
    }
  }

  const adjacency = new Map(states.map((s) => [s.id, s.edges.filter((e) => previous.has(e.to)).map((e) => e.to.id)]))
  const byId = new Map(states.map((s) => [s.id, s]))
  let zenoExcluded = 0
  for (const component of computeTarjanSccs([...byId.keys()], adjacency)) {
    const first = component[0]!
    if (component.length === 1 && !adjacency.get(first)?.includes(first)) continue
    const members = new Set(component)
    const progressEdges = component.flatMap((id) => byId.get(id)!.edges).filter((edge) => edge.progress && members.has(edge.to.id))
    const progress = progressEdges.find((edge) => edge.from === edge.to) ?? progressEdges[0]
    if (progress === undefined) {
      zenoExcluded += 1
      continue
    }
    const back = reachable(progress.to, (zone) => members.has(zone.id)).previous
    const cycle = [progress, ...edgePath(progress.from, (zone) => back.get(zone))]
    const prefix = edgePath(progress.from, (zone) => previous.get(zone))
    const location = progress.from.location.source.id
    return {
      zenoExcluded,
      replay: { state: progress.from, suffix: [...prefix, ...cycle], reason: "cycle" },
      violation: {
        location,
        message: `Reachable time-divergent cycle through "${location}" avoids target forever.`,
        ...reconstructZonePath(start, prefix),
        cycle: locationPath(progress.from, cycle),
        cycleTransitions: cycle.map((edge) => edge.transition),
      },
    }
  }

  const zenoOnly = zenoExcluded === 0 ? undefined : withoutRouteToTarget(states, target)
  if (zenoOnly !== undefined) {
    const location = zenoOnly.location.source.id
    return {
      zenoExcluded,
      zenoOnly: {
        location,
        message: `Location "${location}" has no route to the target and only Zeno continuations.`,
        ...reconstructZonePath(
          start,
          edgePath(zenoOnly, (zone) => previous.get(zone))
        ),
      },
    }
  }
  return { zenoExcluded }
}
