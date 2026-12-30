// lemmascript-exempt(io-adapter): Non-Zeno cycle filtering and timed liveness checker over DBM zone graphs.
import { computeTarjanSccs } from "../statechart/expand"
import type { Dbm } from "./dbm"
import type { ClockConstraint, TimedLocation, TimedTransition } from "./types"

/** One reachable zone graph vertex. */
export interface ZoneState {
  readonly id: string
  readonly locationId: string
  readonly dbm: Dbm
  readonly path: readonly string[]
}

/** One directed transition between zone vertices. */
export interface ZoneEdge {
  readonly fromId: string
  readonly toId: string
  readonly transition: TimedTransition
}

const hasFiniteUpperInvariant = (loc: TimedLocation | undefined): boolean =>
  (loc?.invariants ?? []).some((c) => (c.op === "<=" || c.op === "<" || c.op === "==") && Number.isFinite(c.value))

const isPositiveLowerBound = (c: ClockConstraint): boolean =>
  (c.op === ">=" && c.value > 0) || (c.op === ">" && c.value >= 0) || (c.op === "==" && c.value > 0)

/** Return true when an SCC admits positive divergent time progress (not a Zeno cycle). */
export const isSccNonZeno = (
  scc: readonly string[],
  edges: readonly ZoneEdge[],
  zoneMap: ReadonlyMap<string, ZoneState>,
  locMap: ReadonlyMap<string, TimedLocation>
): boolean => {
  const sccSet = new Set(scc)
  const sccEdges = edges.filter((e) => sccSet.has(e.fromId) && sccSet.has(e.toId))
  const resetClocks = new Set<string>()
  const positiveLowerBoundedClocks = new Set<string>()
  let hasUpperBoundConstraint = false

  for (const e of sccEdges) {
    for (const r of e.transition.resets ?? []) resetClocks.add(r)
    for (const g of e.transition.guards ?? []) {
      if (isPositiveLowerBound(g)) positiveLowerBoundedClocks.add(g.clock)
      if (g.op === "<=" || g.op === "<" || g.op === "==") hasUpperBoundConstraint = true
    }
  }

  for (const c of resetClocks) {
    if (positiveLowerBoundedClocks.has(c)) return true
  }

  const hasUnboundedLoc = scc.some((id) => !hasFiniteUpperInvariant(locMap.get(zoneMap.get(id)?.locationId ?? "")))
  if (resetClocks.size === 0 && hasUnboundedLoc) return true
  if (!hasUpperBoundConstraint && hasUnboundedLoc) return true
  return false
}

/** Check timed AF(`targetPred`) from `startId`, flagging reachable ¬target sinks and non-Zeno cycles. */
export const findTimedLivenessViolation = (
  startId: string,
  targetPred: (locId: string) => boolean,
  adj: ReadonlyMap<string, readonly string[]>,
  edges: readonly ZoneEdge[],
  zoneMap: ReadonlyMap<string, ZoneState>,
  locMap: ReadonlyMap<string, TimedLocation>
): { readonly violation?: { readonly message: string; readonly counterexample: readonly string[] }; readonly zenoExcluded: number } => {
  if (targetPred(zoneMap.get(startId)?.locationId ?? "")) return { zenoExcluded: 0 }

  const subIds: string[] = [startId]
  const seen = new Set<string>([startId])
  let head = 0
  while (head < subIds.length) {
    const cur = subIds[head]
    head += 1
    if (cur === undefined) break
    const curZone = zoneMap.get(cur)
    const nexts = adj.get(cur) ?? []
    if (nexts.length === 0 && curZone !== undefined) {
      return {
        zenoExcluded: 0,
        violation: {
          message: `Reachable timed sink location "${curZone.locationId}" never satisfies target.`,
          counterexample: curZone.path,
        },
      }
    }
    for (const next of nexts) {
      if (targetPred(zoneMap.get(next)?.locationId ?? "")) continue
      if (!seen.has(next)) {
        seen.add(next)
        subIds.push(next)
      }
    }
  }

  const subAdj = new Map<string, string[]>()
  for (const id of subIds) {
    subAdj.set(
      id,
      (adj.get(id) ?? []).filter((n) => seen.has(n))
    )
  }

  const sccs = computeTarjanSccs(subIds, subAdj)
  let zenoExcluded = 0
  for (const scc of sccs) {
    const first = scc[0]
    if (first === undefined) continue
    const isCyclic = scc.length > 1 || (subAdj.get(first) ?? []).includes(first)
    if (!isCyclic) continue
    if (!isSccNonZeno(scc, edges, zoneMap, locMap)) {
      zenoExcluded += 1
      continue
    }
    const z = zoneMap.get(first)
    return {
      zenoExcluded,
      violation: {
        message: `Reachable non-Zeno cycle through "${z?.locationId ?? first}" avoids target forever.`,
        counterexample: z?.path ?? [first],
      },
    }
  }

  return { zenoExcluded }
}
