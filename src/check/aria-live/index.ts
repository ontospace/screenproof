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
  /** Zero-based transition indices for replay in an automaton. */
  readonly path?: readonly number[]
}

export interface AriaLiveReport {
  readonly ok: boolean
  readonly inconclusive?: boolean
  readonly reason?: string
  readonly exploredStates?: number
  /** Window maxima saturate at the first violation only for cyclic graphs. */
  readonly saturated?: boolean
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
  /** Elapsed time before this event in decimal milliseconds. Omitted means zero. */
  readonly dtMs?: number
  /** An absent message makes no assertion about message identity. */
  readonly message?: string
}

export interface AriaLiveAutomaton {
  readonly initial: string
  readonly states: readonly string[]
  readonly transitions: readonly AriaLiveTransition[]
}

export interface AriaLiveLimits {
  readonly maxStates?: number
  readonly maxTransitions?: number
  readonly signal?: AbortSignal
}

export { verifyAriaLiveAutomaton, verifyAriaLiveTrace } from "./explore"
