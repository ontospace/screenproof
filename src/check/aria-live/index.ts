// P16b temporal aria-live pre-mount persistence and sliding-window anti-storm model checker.
import type { ProofLevel } from "../../receipt"

export type AriaLivePoliteness = "polite" | "assertive" | "off"

export type AriaLiveEvent =
  | {
      readonly kind: "mount"
      readonly regionId: string
      readonly politeness: AriaLivePoliteness
      readonly timeMs: number
    }
  | {
      readonly kind: "unmount"
      readonly regionId: string
      readonly timeMs: number
    }
  | {
      readonly kind: "announce"
      readonly regionId: string
      readonly message: string
      readonly politeness?: AriaLivePoliteness
      readonly timeMs: number
    }
  | {
      readonly kind: "tick"
      readonly timeMs: number
    }

export interface AriaLivePolicy {
  /** Minimum time (ms) a region must stay mounted before its first announcement. */
  readonly minPreMountLeadMs?: number
  /** Minimum time (ms) a region must remain mounted after an announcement. */
  readonly minPostAnnouncePersistMs?: number
  /** Sliding window size (ms) for announcement rate checks. */
  readonly windowMs?: number
  /** Maximum announcements allowed per region inside any sliding window. */
  readonly maxAnnouncementsPerWindow?: number
  /** Maximum assertive announcements allowed globally inside any sliding window. */
  readonly maxAssertivePerWindow?: number
  /** Window (ms) in which identical consecutive/repeated messages on a region are flagged. */
  readonly dedupeWindowMs?: number
  /** Whether announcing to an `aria-live="off"` region should be flagged. */
  readonly disallowOffAnnounce?: boolean
}

export type AriaLiveFindingCode =
  | "announce-before-mount"
  | "announce-on-mount-tick"
  | "announce-after-unmount"
  | "unmount-before-persist"
  | "announce-on-off-region"
  | "rate-limit-storm"
  | "assertive-storm"
  | "duplicate-announcement"
  | "non-monotonic-time"

export interface AriaLiveFinding {
  readonly code: AriaLiveFindingCode
  readonly severity: "error" | "warn"
  readonly regionId: string
  readonly eventIndex: number
  readonly timeMs: number
  readonly message: string
  readonly counterexample?: string
}

export interface AriaLiveReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checkedEvents: number
  readonly maxWindowCount: number
  readonly maxAssertiveWindowCount: number
  readonly findings: readonly AriaLiveFinding[]
}

export interface AriaLiveTransition {
  readonly from: string
  readonly to: string
  readonly event: AriaLiveEvent["kind"]
  readonly regionId?: string
  readonly politeness?: AriaLivePoliteness
  readonly dtMs?: number
}

export interface AriaLiveAutomaton {
  readonly initial: string
  readonly states: readonly string[]
  readonly transitions: readonly AriaLiveTransition[]
}

interface RegionState {
  mounted: boolean
  everMounted: boolean
  mountedAtMs: number
  unmountedAtMs: number | undefined
  politeness: AriaLivePoliteness
  lastAnnounceAtMs: number | undefined
  recentTimes: number[]
  recentMessages: { readonly message: string; readonly timeMs: number }[]
}

const getOrCreateRegion = (map: Map<string, RegionState>, regionId: string): RegionState => {
  const existing = map.get(regionId)
  if (existing !== undefined) return existing
  const created: RegionState = {
    mounted: false,
    everMounted: false,
    mountedAtMs: -1,
    unmountedAtMs: undefined,
    politeness: "polite",
    lastAnnounceAtMs: undefined,
    recentTimes: [],
    recentMessages: [],
  }
  map.set(regionId, created)
  return created
}

const pruneOlderThan = (times: number[], cutoffMs: number): number[] => {
  const kept: number[] = []
  for (const t of times) {
    if (t > cutoffMs) kept.push(t)
  }
  return kept
}

const recordWindowHit = (times: number[], cutoffMs: number, timeMs: number): number[] => {
  const next = pruneOlderThan(times, cutoffMs)
  next.push(timeMs)
  return next
}

/**
 * Verify P16b temporal `aria-live` pre-mount persistence and sliding-window
 * anti-storm rate bounds over an ordered event trace.
 */
export const verifyAriaLiveTrace = (events: readonly AriaLiveEvent[], policy: AriaLivePolicy = {}): AriaLiveReport => {
  const minPreMountLeadMs = policy.minPreMountLeadMs ?? 16
  const minPostAnnouncePersistMs = policy.minPostAnnouncePersistMs ?? 50
  const windowMs = policy.windowMs ?? 1000
  const maxPerWindow = policy.maxAnnouncementsPerWindow ?? 3
  const maxAssertivePerWindow = policy.maxAssertivePerWindow ?? 2
  const dedupeWindowMs = policy.dedupeWindowMs ?? 1000
  const disallowOff = policy.disallowOffAnnounce ?? true

  const regions = new Map<string, RegionState>()
  const findings: AriaLiveFinding[] = []
  let assertiveTimes: number[] = []
  let maxWindowCount = 0
  let maxAssertiveWindowCount = 0
  let prevTime = -Infinity

  for (let i = 0; i < events.length; i += 1) {
    const ev = events[i]
    if (ev === undefined) continue

    if (ev.timeMs < prevTime) {
      findings.push({
        code: "non-monotonic-time",
        severity: "error",
        regionId: ev.kind === "tick" ? "*" : ev.regionId,
        eventIndex: i,
        timeMs: ev.timeMs,
        message: `Event timestamp ${ev.timeMs}ms precedes previous event ${prevTime}ms.`,
      })
    }
    prevTime = Math.max(prevTime, ev.timeMs)

    if (ev.kind === "tick") continue

    const state = getOrCreateRegion(regions, ev.regionId)

    if (ev.kind === "mount") {
      state.mounted = true
      state.everMounted = true
      state.mountedAtMs = ev.timeMs
      state.unmountedAtMs = undefined
      state.politeness = ev.politeness
      continue
    }

    if (ev.kind === "unmount") {
      if (state.mounted && state.lastAnnounceAtMs !== undefined) {
        const persistedMs = ev.timeMs - state.lastAnnounceAtMs
        if (persistedMs < minPostAnnouncePersistMs) {
          findings.push({
            code: "unmount-before-persist",
            severity: "error",
            regionId: ev.regionId,
            eventIndex: i,
            timeMs: ev.timeMs,
            message: `Region "${ev.regionId}" unmounted ${persistedMs}ms after announce (< ${minPostAnnouncePersistMs}ms minimum).`,
            counterexample: `announce@${state.lastAnnounceAtMs}ms -> unmount@${ev.timeMs}ms`,
          })
        }
      }
      state.mounted = false
      state.unmountedAtMs = ev.timeMs
      continue
    }

    const effectivePoliteness = ev.politeness ?? state.politeness
    if (!state.everMounted) {
      findings.push({
        code: "announce-before-mount",
        severity: "error",
        regionId: ev.regionId,
        eventIndex: i,
        timeMs: ev.timeMs,
        message: `Announcement sent to "${ev.regionId}" before the live region was mounted.`,
        counterexample: `announce("${ev.message}")@${ev.timeMs}ms with no prior mount`,
      })
    } else if (!state.mounted) {
      findings.push({
        code: "announce-after-unmount",
        severity: "error",
        regionId: ev.regionId,
        eventIndex: i,
        timeMs: ev.timeMs,
        message: `Announcement sent to unmounted region "${ev.regionId}" (unmounted at ${state.unmountedAtMs ?? "?"}ms).`,
        counterexample: `unmount@${state.unmountedAtMs ?? "?"}ms -> announce("${ev.message}")@${ev.timeMs}ms`,
      })
    } else {
      const leadMs = ev.timeMs - state.mountedAtMs
      if (leadMs < minPreMountLeadMs) {
        findings.push({
          code: "announce-on-mount-tick",
          severity: "error",
          regionId: ev.regionId,
          eventIndex: i,
          timeMs: ev.timeMs,
          message: `Region "${ev.regionId}" announced ${leadMs}ms after mount (< ${minPreMountLeadMs}ms pre-mount persistence).`,
          counterexample: `mount@${state.mountedAtMs}ms -> announce("${ev.message}")@${ev.timeMs}ms`,
        })
      }
    }

    if (disallowOff && effectivePoliteness === "off") {
      findings.push({
        code: "announce-on-off-region",
        severity: "warn",
        regionId: ev.regionId,
        eventIndex: i,
        timeMs: ev.timeMs,
        message: `Announcement sent to "${ev.regionId}" while aria-live="off".`,
      })
    }

    state.lastAnnounceAtMs = ev.timeMs
    const cutoff = ev.timeMs - windowMs
    state.recentTimes = recordWindowHit(state.recentTimes, cutoff, ev.timeMs)
    if (state.recentTimes.length > maxWindowCount) maxWindowCount = state.recentTimes.length
    if (state.recentTimes.length > maxPerWindow) {
      findings.push({
        code: "rate-limit-storm",
        severity: "error",
        regionId: ev.regionId,
        eventIndex: i,
        timeMs: ev.timeMs,
        message: `Region "${ev.regionId}" emitted ${state.recentTimes.length} announcements within ${windowMs}ms (limit ${maxPerWindow}).`,
        counterexample: `window [${state.recentTimes.join("ms, ")}ms]`,
      })
    }

    if (effectivePoliteness === "assertive") {
      assertiveTimes = recordWindowHit(assertiveTimes, cutoff, ev.timeMs)
      if (assertiveTimes.length > maxAssertiveWindowCount) maxAssertiveWindowCount = assertiveTimes.length
      if (assertiveTimes.length > maxAssertivePerWindow) {
        findings.push({
          code: "assertive-storm",
          severity: "error",
          regionId: ev.regionId,
          eventIndex: i,
          timeMs: ev.timeMs,
          message: `Global assertive live announcements reached ${assertiveTimes.length} within ${windowMs}ms (limit ${maxAssertivePerWindow}).`,
          counterexample: `assertive window [${assertiveTimes.join("ms, ")}ms]`,
        })
      }
    }

    const dedupeCutoff = ev.timeMs - dedupeWindowMs
    const keptMsgs: { readonly message: string; readonly timeMs: number }[] = []
    let duplicate = false
    for (const prev of state.recentMessages) {
      if (prev.timeMs > dedupeCutoff) {
        keptMsgs.push(prev)
        if (prev.message === ev.message) duplicate = true
      }
    }
    if (duplicate) {
      findings.push({
        code: "duplicate-announcement",
        severity: "warn",
        regionId: ev.regionId,
        eventIndex: i,
        timeMs: ev.timeMs,
        message: `Duplicate announcement "${ev.message}" on "${ev.regionId}" within ${dedupeWindowMs}ms.`,
      })
    }
    keptMsgs.push({ message: ev.message, timeMs: ev.timeMs })
    state.recentMessages = keptMsgs
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "model-checked",
    checkedEvents: events.length,
    maxWindowCount,
    maxAssertiveWindowCount,
    findings,
  }
}

/**
 * Exhaustively model-check a finite-state aria-live lifecycle automaton
 * to prove no reachable path announces while unmounted or without pre-mount persistence.
 */
export const verifyAriaLiveAutomaton = (automaton: AriaLiveAutomaton, regionId: string): AriaLiveReport => {
  const outgoing = new Map<string, AriaLiveTransition[]>()
  for (const state of automaton.states) outgoing.set(state, [])
  for (const tx of automaton.transitions) {
    if (tx.regionId !== undefined && tx.regionId !== regionId) continue
    const list = outgoing.get(tx.from)
    if (list !== undefined) list.push(tx)
  }

  interface AbsState {
    readonly node: string
    readonly mountPhase: "none" | "same-tick" | "persisted"
  }

  const keyOf = (s: AbsState): string => `${s.node}|${s.mountPhase}`
  const visited = new Set<string>()
  const findings: AriaLiveFinding[] = []
  const queue: { readonly state: AbsState; readonly path: readonly string[] }[] = [{ state: { node: automaton.initial, mountPhase: "none" }, path: [automaton.initial] }]
  visited.add(keyOf({ node: automaton.initial, mountPhase: "none" }))

  let head = 0
  let checked = 0
  while (head < queue.length) {
    const item = queue[head]
    head += 1
    if (item === undefined) continue
    for (const tx of outgoing.get(item.state.node) ?? []) {
      checked += 1
      let nextPhase = item.state.mountPhase
      if (tx.event === "mount") {
        nextPhase = "same-tick"
      } else if (tx.event === "unmount") {
        nextPhase = "none"
      } else if (tx.event === "tick") {
        if (nextPhase === "same-tick") nextPhase = "persisted"
      } else if (tx.event === "announce") {
        if (item.state.mountPhase === "none") {
          findings.push({
            code: "announce-before-mount",
            severity: "error",
            regionId,
            eventIndex: checked,
            timeMs: 0,
            message: `Reachable announce from "${tx.from}" while region "${regionId}" is not mounted.`,
            counterexample: [...item.path, `announce->${tx.to}`].join(" -> "),
          })
        } else if (item.state.mountPhase === "same-tick") {
          findings.push({
            code: "announce-on-mount-tick",
            severity: "error",
            regionId,
            eventIndex: checked,
            timeMs: 0,
            message: `Reachable announce from "${tx.from}" in same tick as mount without persistence tick.`,
            counterexample: [...item.path, `announce->${tx.to}`].join(" -> "),
          })
        }
      }
      const next: AbsState = { node: tx.to, mountPhase: nextPhase }
      const k = keyOf(next)
      if (!visited.has(k)) {
        visited.add(k)
        queue.push({ state: next, path: [...item.path, tx.to] })
      }
    }
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "model-checked",
    checkedEvents: checked,
    maxWindowCount: 0,
    maxAssertiveWindowCount: 0,
    findings,
  }
}
