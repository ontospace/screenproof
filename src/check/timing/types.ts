// Type contracts for P9 continuous-time DBM timed automata and timed liveness properties.

/** Comparison operator for a clock constraint. */
export type ClockOp = "<" | "<=" | "==" | ">=" | ">"

/** A clock guard or location invariant (`clock op value`, or `clock - clock2 op value`). */
export interface ClockConstraint {
  readonly clock: string
  readonly minusClock?: string
  readonly op: ClockOp
  readonly value: number
}

/** One control location of a timed automaton. */
export interface TimedLocation {
  readonly id: string
  readonly invariants?: readonly ClockConstraint[]
  readonly tags?: readonly string[]
  readonly isTerminal?: boolean
  readonly isCleanup?: boolean
  readonly activeTimers?: readonly string[]
  readonly urgent?: boolean
  readonly committed?: boolean
}

/** One discrete edge of a timed automaton. */
export interface TimedTransition {
  readonly id: string
  readonly from: string
  readonly to: string
  readonly event: string
  readonly guards?: readonly ClockConstraint[]
  readonly resets?: readonly string[]
}

/** Complete timed automaton definition. */
export interface TimedAutomaton {
  readonly id: string
  readonly clocks: readonly string[]
  readonly initial: string
  readonly locations: readonly TimedLocation[]
  readonly transitions: readonly TimedTransition[]
}

/** Options controlling bounded DBM zone exploration. */
export interface TimingOptions {
  readonly maxZones?: number
}

/** Timed safety/liveness properties checked over the DBM zone graph. */
export type TimingProperty =
  | { readonly kind: "invariant"; readonly id: string; readonly forbiddenTag: string }
  | { readonly kind: "liveness"; readonly id: string; readonly triggerTag: string; readonly targetTag: string }
  | { readonly kind: "af"; readonly id: string; readonly targetTag: string }
  | { readonly kind: "deadline"; readonly id: string; readonly tag: string; readonly clock: string; readonly maxValue: number }
  | { readonly kind: "timerCleanup"; readonly id: string; readonly cleanupTag: string; readonly timerClocks: readonly string[] }

/** Machine-readable finding codes for P9 timed verification. */
export type TimingFindingCode =
  | "forbidden-reachable"
  | "liveness-violation"
  | "deadline-exceeded"
  | "timer-leak"
  | "deadlock"
  | "zone-cap-exceeded"
  | "zeno-only"
  | "witness-inconclusive"
  | "invalid-model"
  | "invalid-initial"
  | "invalid-target"
  | "unknown-clock"

/** One P9 timed verification finding. */
export interface TimingFinding {
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: TimingFindingCode
  readonly propertyId: string
  readonly location: string
  readonly message: string
  readonly counterexample?: readonly string[]
  readonly counterexampleTransitions?: readonly string[]
  /** Exact clock valuation at the end of a replayed path, in decimal integers or fractions. */
  readonly clockWitness?: Readonly<Record<string, string>>
  readonly cycle?: readonly string[]
  readonly cycleTransitions?: readonly string[]
  readonly zenoExcludedCount?: number
}

/** Aggregate result of `verifyTimedAutomaton`. */
export interface TimingReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly zoneCount: number
  readonly zenoCyclesExcluded: number
  readonly cMax: Readonly<Record<string, number>>
  readonly findings: readonly TimingFinding[]
}
