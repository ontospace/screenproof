// Type contracts for hierarchical/parallel statecharts, product expansion, temporal CTL/LTL properties, diffs, and exports.

/** Node kind in a hierarchical Harel statechart. */
export type StateNodeKind = "root" | "compound" | "parallel" | "atomic"

/** History pseudostate mode for compound states. */
export type HistoryMode = "shallow" | "deep"

/** A single state node in a hierarchical UI statechart. */
export interface StateNode {
  readonly id: string
  readonly kind: StateNodeKind
  readonly parent?: string
  readonly initialChild?: string
  readonly history?: HistoryMode
  readonly regions?: readonly string[]
  readonly tags?: readonly string[]
  readonly requiredControls?: readonly string[]
  readonly isTerminal?: boolean
  readonly isRecoveryTarget?: boolean
}

/** Classification of a statechart transition. */
export type TransitionKind = "normal" | "global" | "recovery" | "external"

/** A directed transition between two state nodes. */
export interface Transition {
  readonly id: string
  readonly from: string
  readonly to: string
  readonly event: string
  /** Boolean literals/connectives are interpreted. Other guard conditions remain opaque. */
  readonly guard?: string
  readonly kind: TransitionKind
  readonly actionKey?: string
}

/** Complete hierarchical/parallel UI statechart definition. */
export interface Statechart {
  readonly id: string
  readonly initial: string
  readonly nodes: readonly StateNode[]
  readonly transitions: readonly Transition[]
  readonly expectedActions?: readonly string[]
  readonly errorStates?: readonly string[]
}

/** Options controlling bounded product expansion. */
export interface StatechartOptions {
  readonly maxConfigurations?: number
}

/** One reachable expanded state configuration (parallel regions + history memory). */
export interface ExpandedConfiguration {
  /** Opaque, collision-free identity for the active leaves and history. */
  readonly key: string
  readonly activeLeaves: readonly string[]
  readonly activeNodes: readonly string[]
  readonly history: Readonly<Record<string, readonly string[]>>
  readonly tags: readonly string[]
  readonly isTerminal: boolean
  readonly isRecoveryTarget: boolean
}

/** One directed transition between expanded configurations. */
export interface ExpandedEdge {
  readonly fromKey: string
  readonly toKey: string
  readonly transitionId: string
  readonly event: string
  readonly kind: TransitionKind
  readonly actionKey?: string
  readonly guardAbstracted: boolean
  readonly guard?: string
}

/** Result of hierarchical/parallel product expansion with shallow/deep history. */
export interface ExpandedStatechart {
  readonly initialKey?: string
  readonly configurations: readonly ExpandedConfiguration[]
  readonly edges: readonly ExpandedEdge[]
  readonly usedActions: readonly string[]
  readonly guardAbstracted: boolean
  readonly inconclusive: boolean
  readonly maxConfigurations: number
  /** Sources with an enabled successor outside the explored prefix. These are never sinks. */
  readonly frontier?: readonly string[]
}

/** Machine-readable finding codes reported by `verifyStatechart`. */
export type StatechartFindingCode =
  | "dead-end"
  | "unreachable-state"
  | "unreachable-action"
  | "unrecoverable-error"
  | "invalid-initial"
  | "invalid-target"
  | "invalid-transition"
  | "invalid-hierarchy"
  | "invalid-bound"
  | "duplicate-node"
  | "duplicate-transition"
  | "orphan-parent"
  | "parent-cycle"
  | "initial-cycle"
  | "empty-parallel-region"
  | "nondeterministic-transition"
  | "configuration-cap-exceeded"
  | "guard-abstracted"

/** One structural or behavioral finding produced by statechart verification. */
export interface StatechartFinding {
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: StatechartFindingCode
  readonly nodeId: string
  readonly message: string
  readonly path?: readonly string[]
  readonly transitionIds?: readonly string[]
  readonly guardAbstracted?: boolean
}

/** Result of verifying a hierarchical/parallel statechart. */
export interface StatechartReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly guardAbstracted: boolean
  readonly configurationCount: number
  readonly reachableNodes: readonly string[]
  readonly deadEndNodes: readonly string[]
  readonly unreachableNodes: readonly string[]
  readonly unreachableActions: readonly string[]
  readonly unrecoverableErrorStates: readonly string[]
  readonly findings: readonly StatechartFinding[]
}

/** Temporal logic properties verified over expanded statechart graphs. */
export type TemporalProperty =
  | { readonly kind: "always"; readonly id: string; readonly tag: string }
  | { readonly kind: "neverTogether"; readonly id: string; readonly tagA: string; readonly tagB: string }
  | { readonly kind: "af"; readonly id: string; readonly tag: string }
  | { readonly kind: "agImpliesAf"; readonly id: string; readonly triggerTag: string; readonly targetTag: string }
  | { readonly kind: "strongUntil"; readonly id: string; readonly holdTag: string; readonly targetTag: string }
  | { readonly kind: "eventuallyAfter"; readonly id: string; readonly triggerTag: string; readonly targetTag: string }
  | { readonly kind: "nextMustBe"; readonly id: string; readonly fromTag: string; readonly allowedNextTags: readonly string[] }
  | { readonly kind: "forbiddenUntil"; readonly id: string; readonly startTag: string; readonly forbiddenTag: string; readonly releaseTag: string }

/** Result of checking one temporal property. */
export interface TemporalFinding {
  readonly propertyId: string
  readonly kind: TemporalProperty["kind"] | "invalid"
  readonly ok: boolean
  readonly message: string
  readonly counterexample?: readonly string[]
  /** Ordered cycle. Its last configuration transitions back to its first, where the prefix ends. */
  readonly cycle?: readonly string[]
  readonly reason?: "sink" | "cycle" | "invariant" | "next" | "forbidden" | "inconclusive"
  readonly guardAbstracted?: boolean
}

/** Aggregate result of `verifyTemporalProperties`. */
export interface TemporalReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly guardAbstracted: boolean
  readonly configurationCount: number
  readonly checkedCount: number
  readonly findings: readonly TemporalFinding[]
}

/** Structural and behavioral diff between two statecharts. */
export interface StatechartDiff {
  readonly addedStates: readonly string[]
  readonly removedStates: readonly string[]
  readonly changedStates?: readonly string[]
  readonly initialChanged?: boolean
  readonly addedActions: readonly string[]
  readonly removedActions: readonly string[]
  readonly addedDeadEnds: readonly string[]
  readonly resolvedDeadEnds: readonly string[]
  readonly addedTransitions: readonly string[]
  readonly removedTransitions: readonly string[]
  readonly inconclusive?: boolean
  readonly equivalent: boolean
}

/** Structured graph representation for kinetic/interactive statechart viewers. */
export interface KineticGraph {
  readonly id: string
  readonly initial: string
  readonly nodes: readonly {
    readonly id: string
    readonly kind: StateNodeKind
    readonly parent?: string
    readonly initialChild?: string
    readonly history?: HistoryMode
    readonly regions: readonly string[]
    readonly tags: readonly string[]
    readonly isError: boolean
    readonly isRecoveryTarget: boolean
    readonly isTerminal: boolean
  }[]
  readonly edges: readonly {
    readonly id: string
    readonly from: string
    readonly to: string
    readonly event: string
    readonly kind: TransitionKind
    readonly guard?: string
    readonly guardAbstracted: boolean
    readonly actionKey?: string
  }[]
}
