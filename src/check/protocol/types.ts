// Type contracts for P6 declarative async session-type FSM verification.

/** Message direction in one session role FSM. */
export type SessionDirection = "send" | "recv"

/** One labeled transition in a session role FSM. */
export interface SessionStep {
  readonly id?: string
  readonly from: string
  readonly to: string
  readonly direction: SessionDirection
  readonly message: string
  /** Omitted payload types match any declared type. */
  readonly payloadType?: string
}

/** A session role automaton (e.g. client or server). */
export interface SessionRole {
  readonly name: string
  readonly initial: string
  readonly states: readonly string[]
  readonly terminalStates: readonly string[]
  readonly steps: readonly SessionStep[]
}

/** Options for bounded asynchronous session-type verification. */
export interface SessionProtocolOptions {
  readonly maxQueueDepth?: number
  readonly maxProductStates?: number
}

/** Machine-readable finding codes for session protocol verification. */
export type ProtocolFindingCode =
  | "deadlock"
  | "orphan-message"
  | "unexpected-message"
  | "type-mismatch"
  | "unreachable-branch"
  | "invalid-initial"
  | "invalid-target"
  | "invalid-terminal"
  | "invalid-step"
  | "invalid-bound"
  | "duplicate-state"
  | "queue-cap-exceeded"
  | "state-cap-exceeded"

/** One session protocol finding. */
export interface ProtocolFinding {
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: ProtocolFindingCode
  readonly message: string
  readonly location: string
  readonly trace?: readonly string[]
  readonly steps?: readonly ProtocolTraceStep[]
}

/** One replayable role-local transition in a protocol witness. */
export interface ProtocolTraceStep {
  readonly role: "A" | "B"
  /** Zero-based index in the declared role's steps. */
  readonly index: number
}

/** Result of verifying two asynchronous session roles. */
export interface ProtocolReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly exploredStates: number
  readonly unreachableStatesA: readonly string[]
  readonly unreachableStatesB: readonly string[]
  readonly findings: readonly ProtocolFinding[]
}
