// lemmascript-exempt(io-adapter): P9 timed automaton verifier using DBM zones, M-extrapolation, maxZones cap, and non-Zeno cycle filtering.
import {
  canClockExceed,
  canonicalizeDbm,
  cloneDbm,
  createInitialDbm,
  dbmKey,
  delayUpDbm,
  extrapolateDbm,
  intersectConstraint,
  isDbmEmpty,
  isDbmIncluded,
  resetClockDbm,
} from "./dbm"
import type { Dbm } from "./dbm"
import { findTimedLivenessViolation, type ZoneEdge, type ZoneState } from "./liveness"
import { isTimingClean, isZoneCapExceeded } from "./rules"
import type { ClockConstraint, TimedAutomaton, TimedLocation, TimedTransition, TimingFinding, TimingOptions, TimingProperty, TimingReport } from "./types"

const DEFAULT_MAX_ZONES = 1000

const computeCMax = (auto: TimedAutomaton): { cMax: number[]; cMaxByName: Record<string, number>; clockIndex: Map<string, number> } => {
  const clockIndex = new Map<string, number>()
  const cMax: number[] = [0]
  auto.clocks.forEach((name, idx) => {
    clockIndex.set(name, idx + 1)
    cMax.push(0)
  })
  const bump = (c: ClockConstraint): void => {
    const ci = clockIndex.get(c.clock)
    if (ci !== undefined && Math.abs(c.value) > (cMax[ci] ?? 0)) cMax[ci] = Math.abs(c.value)
    if (c.minusClock !== undefined) {
      const cj = clockIndex.get(c.minusClock)
      if (cj !== undefined && Math.abs(c.value) > (cMax[cj] ?? 0)) cMax[cj] = Math.abs(c.value)
    }
  }
  for (const loc of auto.locations) {
    for (const inv of loc.invariants ?? []) bump(inv)
  }
  for (const tx of auto.transitions) {
    for (const g of tx.guards ?? []) bump(g)
  }
  const cMaxByName: Record<string, number> = {}
  auto.clocks.forEach((name, idx) => {
    cMaxByName[name] = cMax[idx + 1] ?? 0
  })
  return { cMax, cMaxByName, clockIndex }
}

const applyConstraints = (dbm: Dbm, constraints: readonly ClockConstraint[], clockIndex: ReadonlyMap<string, number>): boolean => {
  for (const c of constraints) {
    if (!intersectConstraint(dbm, c, clockIndex)) return false
  }
  canonicalizeDbm(dbm)
  return !isDbmEmpty(dbm)
}

/** Verify P9 continuous-time automaton using DBM zones, M-extrapolation, maxZones cap, and non-Zeno cycle filtering. */
export const verifyTimedAutomaton = (
  automaton: TimedAutomaton,
  properties: readonly TimingProperty[],
  options?: TimingOptions
): TimingReport => {
  const maxZones = options?.maxZones ?? DEFAULT_MAX_ZONES
  const findings: TimingFinding[] = []
  const locMap = new Map<string, TimedLocation>()
  for (const loc of automaton.locations) locMap.set(loc.id, loc)

  const { cMax, cMaxByName, clockIndex } = computeCMax(automaton)

  const initLoc = locMap.get(automaton.initial)
  if (initLoc === undefined) {
    findings.push({
      severity: "error",
      code: "invalid-initial",
      propertyId: "structure",
      location: automaton.initial,
      message: `Initial location "${automaton.initial}" does not exist.`,
    })
    return { ok: false, inconclusive: false, zoneCount: 0, zenoCyclesExcluded: 0, cMax: cMaxByName, findings }
  }

  // Validate transition targets and clock references.
  for (const tx of automaton.transitions) {
    if (!locMap.has(tx.from) || !locMap.has(tx.to)) {
      findings.push({
        severity: "error",
        code: "invalid-target",
        propertyId: "structure",
        location: tx.id,
        message: `Transition "${tx.id}" references unknown location.`,
      })
    }
    for (const r of tx.resets ?? []) {
      if (!clockIndex.has(r)) {
        findings.push({
          severity: "error",
          code: "unknown-clock",
          propertyId: "structure",
          location: tx.id,
          message: `Transition "${tx.id}" resets unknown clock "${r}".`,
        })
      }
    }
  }

  const outMap = new Map<string, TimedTransition[]>()
  for (const loc of automaton.locations) outMap.set(loc.id, [])
  for (const tx of automaton.transitions) outMap.get(tx.from)?.push(tx)

  // Zone graph BFS with subsumption & M-extrapolation.
  const zones: ZoneState[] = []
  const zoneMap = new Map<string, ZoneState>()
  const zonesByLoc = new Map<string, ZoneState[]>()
  const seenKeys = new Set<string>()
  const edges: ZoneEdge[] = []
  const adj = new Map<string, string[]>()
  let inconclusive = false

  const initDbm = createInitialDbm(automaton.clocks.length)
  delayUpDbm(initDbm)
  if (applyConstraints(initDbm, initLoc.invariants ?? [], clockIndex)) {
    extrapolateDbm(initDbm, cMax)
    const z0: ZoneState = { id: `z0:${initLoc.id}`, locationId: initLoc.id, dbm: initDbm, path: [initLoc.id] }
    zones.push(z0)
    zoneMap.set(z0.id, z0)
    zonesByLoc.set(initLoc.id, [z0])
    seenKeys.add(`${initLoc.id}|${dbmKey(initDbm)}`)
    adj.set(z0.id, [])
  }

  let head = 0
  while (head < zones.length && !inconclusive) {
    const cur = zones[head]
    head += 1
    if (cur === undefined) break

    for (const tx of outMap.get(cur.locationId) ?? []) {
      const targetLoc = locMap.get(tx.to)
      if (targetLoc === undefined) continue

      const nextDbm = cloneDbm(cur.dbm)
      if (!applyConstraints(nextDbm, tx.guards ?? [], clockIndex)) continue
      for (const r of tx.resets ?? []) {
        const ci = clockIndex.get(r)
        if (ci !== undefined) resetClockDbm(nextDbm, ci)
      }
      canonicalizeDbm(nextDbm)
      if (!applyConstraints(nextDbm, targetLoc.invariants ?? [], clockIndex)) continue
      delayUpDbm(nextDbm)
      if (!applyConstraints(nextDbm, targetLoc.invariants ?? [], clockIndex)) continue
      extrapolateDbm(nextDbm, cMax)

      const key = `${targetLoc.id}|${dbmKey(nextDbm)}`
      const existingList = zonesByLoc.get(targetLoc.id) ?? []
      const subsuming = existingList.find((z) => isDbmIncluded(nextDbm, z.dbm))
      if (subsuming !== undefined) {
        edges.push({ fromId: cur.id, toId: subsuming.id, transition: tx })
        adj.get(cur.id)?.push(subsuming.id)
        continue
      }

      if (isZoneCapExceeded(zones.length, maxZones)) {
        inconclusive = true
        findings.push({
          severity: "inconclusive",
          code: "zone-cap-exceeded",
          propertyId: automaton.id,
          location: automaton.id,
          message: `DBM exploration hit maxZones=${maxZones}; result is inconclusive.`,
        })
        break
      }

      const nextZone: ZoneState = {
        id: `z${zones.length}:${targetLoc.id}`,
        locationId: targetLoc.id,
        dbm: nextDbm,
        path: [...cur.path, targetLoc.id],
      }
      zones.push(nextZone)
      zoneMap.set(nextZone.id, nextZone)
      existingList.push(nextZone)
      zonesByLoc.set(targetLoc.id, existingList)
      seenKeys.add(key)
      adj.set(nextZone.id, [])
      edges.push({ fromId: cur.id, toId: nextZone.id, transition: tx })
      adj.get(cur.id)?.push(nextZone.id)
    }
  }

  const hasTag = (locId: string, tag: string): boolean => {
    if (locId === tag) return true
    return locMap.get(locId)?.tags?.includes(tag) === true
  }

  let zenoCyclesExcluded = 0
  for (const prop of properties) {
    if (inconclusive) {
      findings.push({
        severity: "inconclusive",
        code: "zone-cap-exceeded",
        propertyId: prop.id,
        location: automaton.id,
        message: `Property "${prop.id}" skipped because maxZones=${maxZones} was exceeded.`,
      })
      continue
    }

    if (prop.kind === "invariant") {
      const hit = zones.find((z) => hasTag(z.locationId, prop.forbiddenTag))
      if (hit !== undefined) {
        findings.push({
          severity: "error",
          code: "forbidden-reachable",
          propertyId: prop.id,
          location: hit.locationId,
          message: `Forbidden tag "${prop.forbiddenTag}" is reachable at "${hit.locationId}".`,
          counterexample: hit.path,
        })
      }
    } else if (prop.kind === "deadline") {
      const ci = clockIndex.get(prop.clock)
      if (ci === undefined) {
        findings.push({
          severity: "error",
          code: "unknown-clock",
          propertyId: prop.id,
          location: automaton.id,
          message: `Deadline property "${prop.id}" references unknown clock "${prop.clock}".`,
        })
        continue
      }
      const hit = zones.find((z) => hasTag(z.locationId, prop.tag) && canClockExceed(z.dbm, ci, prop.maxValue))
      if (hit !== undefined) {
        findings.push({
          severity: "error",
          code: "deadline-exceeded",
          propertyId: prop.id,
          location: hit.locationId,
          message: `Location "${hit.locationId}" allows clock "${prop.clock}" to exceed deadline ${prop.maxValue}.`,
          counterexample: hit.path,
        })
      }
    } else if (prop.kind === "timerCleanup") {
      const leak = zones.find((z) => {
        if (!hasTag(z.locationId, prop.cleanupTag)) return false
        const loc = locMap.get(z.locationId)
        return (loc?.activeTimers ?? []).some((t) => prop.timerClocks.includes(t))
      })
      if (leak !== undefined) {
        findings.push({
          severity: "error",
          code: "timer-leak",
          propertyId: prop.id,
          location: leak.locationId,
          message: `Cleanup location "${leak.locationId}" still retains active timer(s).`,
          counterexample: leak.path,
        })
      }
    } else if (prop.kind === "af") {
      const first = zones[0]
      if (first === undefined) continue
      const res = findTimedLivenessViolation(first.id, (id) => hasTag(id, prop.targetTag), adj, edges, zoneMap, locMap)
      zenoCyclesExcluded += res.zenoExcluded
      if (res.violation !== undefined) {
        findings.push({
          severity: "error",
          code: "liveness-violation",
          propertyId: prop.id,
          location: res.violation.counterexample[res.violation.counterexample.length - 1] ?? first.locationId,
          message: res.violation.message,
          counterexample: res.violation.counterexample,
          zenoExcludedCount: res.zenoExcluded,
        })
      }
    } else {
      for (const z of zones) {
        if (!hasTag(z.locationId, prop.triggerTag)) continue
        const res = findTimedLivenessViolation(z.id, (id) => hasTag(id, prop.targetTag), adj, edges, zoneMap, locMap)
        zenoCyclesExcluded += res.zenoExcluded
        if (res.violation !== undefined) {
          findings.push({
            severity: "error",
            code: "liveness-violation",
            propertyId: prop.id,
            location: z.locationId,
            message: res.violation.message,
            counterexample: res.violation.counterexample,
            zenoExcludedCount: res.zenoExcluded,
          })
          break
        }
      }
    }
  }

  const errorCount = findings.filter((f) => f.severity === "error").length
  return {
    ok: !inconclusive && isTimingClean(errorCount),
    inconclusive,
    zoneCount: zones.length,
    zenoCyclesExcluded,
    cMax: cMaxByName,
    findings,
  }
}
