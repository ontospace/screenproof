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
import { findTimedLivenessViolation, reconstructZonePath, type ZoneEdge, type ZoneState } from "./liveness"
import { isTimingClean, isZoneCapExceeded } from "./rules"
import type { ClockConstraint, TimedAutomaton, TimedLocation, TimedTransition, TimingFinding, TimingOptions, TimingProperty, TimingReport } from "./types"

const DEFAULT_MAX_ZONES = 1000

const isUrgentOrCommittedLoc = (loc: TimedLocation | undefined): boolean =>
  loc?.tags?.includes("urgent") === true ||
  loc?.tags?.includes("committed") === true ||
  (loc as { readonly urgent?: boolean } | undefined)?.urgent === true ||
  (loc as { readonly committed?: boolean } | undefined)?.committed === true

const computeCMax = (auto: TimedAutomaton, properties: readonly TimingProperty[]): { cMax: number[]; cMaxByName: Record<string, number>; clockIndex: Map<string, number> } => {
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
  for (const prop of properties) {
    if (prop.kind === "deadline") {
      const ci = clockIndex.get(prop.clock)
      if (ci !== undefined && Math.abs(prop.maxValue) > (cMax[ci] ?? 0)) cMax[ci] = Math.abs(prop.maxValue)
    }
  }
  const cMaxByName: Record<string, number> = {}
  auto.clocks.forEach((name, idx) => {
    cMaxByName[name] = cMax[idx + 1] ?? 0
  })
  return { cMax, cMaxByName, clockIndex }
}

const applyConstraints = (dbm: Dbm, constraints: readonly ClockConstraint[], clockIndex: ReadonlyMap<string, number>): boolean => {
  if (constraints.length === 0) return true
  for (const c of constraints) {
    if (!intersectConstraint(dbm, c, clockIndex)) return false
  }
  canonicalizeDbm(dbm)
  return !isDbmEmpty(dbm)
}

/** Verify P9 continuous-time automaton using DBM zones, M-extrapolation, maxZones cap, and non-Zeno cycle filtering. */
export const verifyTimedAutomaton = (automaton: TimedAutomaton, properties: readonly TimingProperty[], options?: TimingOptions): TimingReport => {
  const maxZones = options?.maxZones ?? DEFAULT_MAX_ZONES
  const findings: TimingFinding[] = []
  const locMap = new Map<string, TimedLocation>()
  for (const loc of automaton.locations) locMap.set(loc.id, loc)

  const { cMax, cMaxByName, clockIndex } = computeCMax(automaton, properties)
  const hasDiagonalConstraints =
    automaton.locations.some((l) => (l.invariants ?? []).some((c) => c.minusClock !== undefined)) ||
    automaton.transitions.some((t) => (t.guards ?? []).some((c) => c.minusClock !== undefined))
  const hasLivenessProperty = properties.some((p) => p.kind === "af" || p.kind === "liveness")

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

  // Zone graph BFS: reachability uses subsumption; liveness SCC graph uses exact zone equality (dbmKey).
  // When diagonal constraints (minusClock) are present, skip M-extrapolation and explore bounded exact zones.
  const zones: ZoneState[] = []
  const zoneMap = new Map<string, ZoneState>()
  const zonesByLoc = new Map<string, ZoneState[]>()
  const exactZonesByKey = new Map<string, ZoneState>()
  const edges: ZoneEdge[] = []
  const adj = new Map<string, string[]>()
  let inconclusive = false

  const initDbm = createInitialDbm(automaton.clocks.length)
  if (!isUrgentOrCommittedLoc(initLoc)) delayUpDbm(initDbm)
  if (applyConstraints(initDbm, initLoc.invariants ?? [], clockIndex)) {
    if (!hasDiagonalConstraints) extrapolateDbm(initDbm, cMax)
    const z0: ZoneState = { id: `z0:${initLoc.id}`, locationId: initLoc.id, dbm: initDbm }
    zones.push(z0)
    zoneMap.set(z0.id, z0)
    zonesByLoc.set(initLoc.id, [z0])
    exactZonesByKey.set(`${initLoc.id}|${dbmKey(initDbm)}`, z0)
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
      // resetClockDbm preserves canonical form.
      for (const r of tx.resets ?? []) {
        const ci = clockIndex.get(r)
        if (ci !== undefined) resetClockDbm(nextDbm, ci)
      }
      const targetInvs = targetLoc.invariants ?? []
      if (!applyConstraints(nextDbm, targetInvs, clockIndex)) continue
      if (!isUrgentOrCommittedLoc(targetLoc)) {
        delayUpDbm(nextDbm)
        if (!applyConstraints(nextDbm, targetInvs, clockIndex)) continue
      }
      if (!hasDiagonalConstraints) extrapolateDbm(nextDbm, cMax)

      const exactKey = `${targetLoc.id}|${dbmKey(nextDbm)}`
      const exactMatch = exactZonesByKey.get(exactKey)
      if (exactMatch !== undefined) {
        edges.push({ fromId: cur.id, toId: exactMatch.id, transition: tx })
        adj.get(cur.id)?.push(exactMatch.id)
        continue
      }

      const existingList = zonesByLoc.get(targetLoc.id) ?? []
      if (!hasLivenessProperty && existingList.some((z) => isDbmIncluded(nextDbm, z.dbm))) {
        continue
      }

      if (isZoneCapExceeded(zones.length, maxZones)) {
        inconclusive = true
        findings.push({
          severity: "inconclusive",
          code: "zone-cap-exceeded",
          propertyId: automaton.id,
          location: automaton.id,
          message: hasDiagonalConstraints
            ? `Exact DBM exploration (diagonal constraints disabled M-extrapolation) hit maxZones=${maxZones}; result is inconclusive.`
            : `DBM exploration hit maxZones=${maxZones}; result is inconclusive.`,
        })
        break
      }

      const nextZone: ZoneState = {
        id: `z${zones.length}:${targetLoc.id}`,
        locationId: targetLoc.id,
        dbm: nextDbm,
        parent: cur,
      }
      zones.push(nextZone)
      zoneMap.set(nextZone.id, nextZone)
      existingList.push(nextZone)
      zonesByLoc.set(targetLoc.id, existingList)
      exactZonesByKey.set(exactKey, nextZone)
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
          counterexample: reconstructZonePath(hit),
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
          counterexample: reconstructZonePath(hit),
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
          counterexample: reconstructZonePath(leak),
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
