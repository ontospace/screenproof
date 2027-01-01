// Type contracts for P4 focus-trap/return-target verification and P16a Focus-Cliff detection.
import type { FocusLifecycleEvidence, FocusLifecycleModel, FocusTraceStep } from "./lifecycle"

/** Kind of focusable UI node or container. */
export type FocusNodeKind = "control" | "modal" | "dialog" | "drawer" | "roving-group" | "body"

/** A node in the static focus graph. */
export interface FocusNode {
  readonly id: string
  readonly kind: FocusNodeKind
  readonly parent?: string
  readonly scope?: string
  readonly focusable?: boolean
  readonly inert?: boolean
  readonly returnTarget?: string
  readonly triggerId?: string
  readonly restoresFocusInternally?: boolean
}

/** Key or user action moving focus between nodes. */
export type FocusEdgeKind = "tab" | "shift-tab" | "arrow" | "escape" | "close" | "open" | "programmatic"

/** A directed focus transition edge. */
export interface FocusEdge {
  readonly from: string
  readonly to: string
  readonly kind: FocusEdgeKind
}

/** An unmount/dismiss/delete event tested for P16a Focus-Cliff (focus dropping to <body>). */
export interface UnmountTransition {
  readonly id: string
  readonly unmountedNodeId: string
  readonly currentlyFocusedId: string
  readonly fallbackFocusId?: string
  readonly reason?: string
}

/** Input graph for P4 + P16a static focus verification. */
export interface FocusGraph {
  readonly initialFocusId: string
  readonly nodes: readonly FocusNode[]
  readonly edges: readonly FocusEdge[]
  readonly unmounts?: readonly UnmountTransition[]
  /** Lifecycle relation for graphs extracted from source. */
  readonly lifecycle?: FocusLifecycleModel
}

/** Machine-readable finding codes emitted by focus verification. */
export type FocusFindingCode =
  | "focus-trap"
  | "missing-return-target"
  | "invalid-return-target"
  | "unreachable-control"
  | "dead-end-focus"
  | "focus-cliff"
  | "invalid-initial-focus"
  | "focus-leaves-modal"
  | "focus-outside-modal"
  | "unsupported-focus-flow"

/** One focus verification finding. */
export interface FocusFinding {
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: FocusFindingCode
  readonly nodeId: string
  readonly message: string
  readonly path?: readonly string[]
  readonly scc?: readonly string[]
  readonly trace?: readonly FocusTraceStep[]
}

/** Result of P4 + P16a focus verification. */
export interface FocusReport {
  readonly ok: boolean
  readonly inconclusive?: boolean
  readonly trapSccs: readonly (readonly string[])[]
  readonly unreachableNodes: readonly string[]
  readonly focusCliffs: readonly string[]
  readonly findings: readonly FocusFinding[]
  readonly evidence?: FocusLifecycleEvidence
}
