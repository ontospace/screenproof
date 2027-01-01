// Continuous-time automaton verification over DBM zones and a time-progress observer.
import { canExceed, exactBoundValue, hasUnboundedDelay, intersect, sampleZone, type ExactZone } from "./exact-zone"
import { exploreTiming, findBlocked, replayTimingPath, type ZoneState } from "./graph"
import { findTimedLivenessViolation, reconstructZonePath } from "./liveness"
import { lowerTiming, validateTiming } from "./model"
import type { TimedAutomaton, TimingFinding, TimingOptions, TimingProperty, TimingReport } from "./types"

const DEFAULT_MAX_ZONES = 1000

const hasTag = (state: ZoneState, tag: string): boolean => state.location.source.id === tag || state.location.source.tags?.includes(tag) === true

const failure = (finding: Pick<TimingFinding, "code" | "propertyId" | "message">, state: ZoneState): TimingFinding => ({
  severity: "error",
  location: state.location.source.id,
  ...finding,
  ...reconstructZonePath(state),
})

/** Verify safety, discrete deadlock freedom, and eventuality along maximal non-Zeno runs. */
export const verifyTimedAutomaton = (automaton: TimedAutomaton, properties: readonly TimingProperty[], options?: TimingOptions): TimingReport => {
  const maxZones = options?.maxZones ?? DEFAULT_MAX_ZONES
  const { findings, cMax } = validateTiming(automaton, properties, maxZones)
  if (findings.length > 0) return { ok: false, inconclusive: false, zoneCount: 0, zenoCyclesExcluded: 0, cMax, findings }

  const model = lowerTiming(automaton, cMax)
  const graph = exploreTiming(model, maxZones, false)
  const zoneCount = graph.states.length
  if (graph.invalidInitial === true) {
    findings.push({
      severity: "error",
      code: "invalid-initial",
      propertyId: "structure",
      location: automaton.initial,
      message: `Initial location "${automaton.initial}" does not admit the all-zero clock valuation at time 0.`,
    })
    return { ok: false, inconclusive: false, zoneCount, zenoCyclesExcluded: 0, cMax, findings }
  }

  const cap = (reason: string, propertyId: string, progress: boolean): void => {
    findings.push({
      severity: "inconclusive",
      code: "zone-cap-exceeded",
      propertyId,
      location: automaton.id,
      message: `${progress ? "Time-progress DBM" : "DBM"} exploration reached maxZones=${maxZones} (${reason}).`,
    })
  }
  // A prefix may refute a universal property. Keep checked outgoing edges and replay
  // their witnesses before reporting which obligations remain unresolved.
  if (graph.cap !== undefined) cap(graph.cap, automaton.id, false)

  const clockWitness = (zone: ExactZone): Readonly<Record<string, string>> => {
    const values = sampleZone(zone)
    return Object.fromEntries(automaton.clocks.map((name, index) => [name, values[index]!]))
  }
  const missingWitness = (state: ZoneState, propertyId: string): void => {
    findings.push({
      severity: "inconclusive",
      code: "witness-inconclusive",
      propertyId,
      location: state.location.source.id,
      message: "Could not replay a candidate violation with exact clock constraints.",
    })
  }

  const deadlocks = new Set<string>()
  for (const state of graph.states) {
    const { id, isTerminal } = state.location.source
    if (!state.blocked || isTerminal === true || deadlocks.has(id)) continue
    deadlocks.add(id)
    const exact = replayTimingPath(state, model)
    const blocked = exact === undefined ? undefined : findBlocked(state, maxZones, exact)
    if (blocked === undefined || blocked === "cap") {
      missingWitness(state, "deadlock-freedom")
      continue
    }
    findings.push({
      ...failure(
        {
          code: "deadlock",
          propertyId: "deadlock-freedom",
          message: `Reachable nonterminal location "${id}" admits a clock valuation with no transition now or after any legal delay.`,
        },
        state
      ),
      clockWitness: clockWitness(blocked),
    })
  }

  const needsProgress = properties.some((p) => p.kind === "af" || p.kind === "liveness")
  const progress = needsProgress ? exploreTiming(model, maxZones, true) : undefined
  let zenoCyclesExcluded = 0
  for (const prop of properties) {
    if (prop.kind === "invariant") {
      const hit = graph.states.find((state) => hasTag(state, prop.forbiddenTag))
      if (hit !== undefined) {
        findings.push(
          failure(
            {
              code: "forbidden-reachable",
              propertyId: prop.id,
              message: `Forbidden tag "${prop.forbiddenTag}" is reachable at "${hit.location.source.id}".`,
            },
            hit
          )
        )
      }
    } else if (prop.kind === "deadline") {
      const clock = model.clockIndex.get(prop.clock)!
      const limit = exactBoundValue(prop.maxValue)
      const hit = graph.states.find((state) => hasTag(state, prop.tag) && canExceed(state.zone, clock, limit))
      if (hit !== undefined) {
        const exact = replayTimingPath(hit, model)
        const exceeded = exact === undefined ? undefined : intersect(exact, { i: 0, j: clock, value: -limit, strict: true })
        if (exceeded === undefined) {
          missingWitness(hit, prop.id)
          continue
        }
        findings.push({
          ...failure(
            {
              code: "deadline-exceeded",
              propertyId: prop.id,
              message: `Location "${hit.location.source.id}" allows clock "${prop.clock}" to exceed deadline ${prop.maxValue}.`,
            },
            hit
          ),
          clockWitness: clockWitness(exceeded),
        })
      }
    } else if (prop.kind === "timerCleanup") {
      const leak = graph.states.find((state) => hasTag(state, prop.cleanupTag) && state.location.source.activeTimers?.some((timer) => prop.timerClocks.includes(timer)) === true)
      if (leak !== undefined) {
        findings.push(
          failure(
            {
              code: "timer-leak",
              propertyId: prop.id,
              message: `Cleanup location "${leak.location.source.id}" still retains active timer(s).`,
            },
            leak
          )
        )
      }
    } else {
      const candidates = progress!.states
      const starts = prop.kind === "af" ? candidates.slice(0, 1) : candidates.filter((state) => hasTag(state, prop.triggerTag))
      let livenessFinding: TimingFinding | undefined
      for (const start of starts) {
        const result = findTimedLivenessViolation(start, (state) => hasTag(state, prop.targetTag))
        zenoCyclesExcluded += result.zenoExcluded
        if (result.zenoOnly !== undefined && progress?.cap === undefined) {
          livenessFinding = {
            severity: "inconclusive",
            code: "zeno-only",
            propertyId: prop.id,
            ...result.zenoOnly,
            zenoExcludedCount: result.zenoExcluded,
          }
        }
        if (result.violation !== undefined && result.replay !== undefined) {
          const { state, suffix, reason } = result.replay
          const exact = replayTimingPath(start, model, suffix)
          const witness = exact !== undefined && reason === "blocked" ? findBlocked(state, maxZones, exact) : undefined
          if (exact === undefined || (reason === "stall" && !hasUnboundedDelay(exact)) || (reason === "blocked" && (witness === undefined || witness === "cap"))) {
            missingWitness(state, prop.id)
            continue
          }
          livenessFinding = {
            severity: "error",
            code: "liveness-violation",
            propertyId: prop.id,
            ...result.violation,
            zenoExcludedCount: result.zenoExcluded,
            ...(witness === undefined || witness === "cap" ? {} : { clockWitness: clockWitness(witness) }),
          }
          break
        }
      }
      if (livenessFinding !== undefined) findings.push(livenessFinding)
      else if (progress?.cap !== undefined) cap(progress.cap, prop.id, true)
      continue
    }
    if (graph.cap !== undefined && !findings.some((f) => f.propertyId === prop.id && f.severity === "error")) cap(graph.cap, prop.id, false)
  }

  return {
    ok: findings.length === 0,
    inconclusive: findings.some((finding) => finding.severity === "inconclusive"),
    zoneCount,
    zenoCyclesExcluded,
    cMax,
    findings,
  }
}
