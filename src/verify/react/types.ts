// Shared types for P11 deep idiomatic React verification and tree composition.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"

/** Closed abstract effect algebra domains tracked during React lowering. */
export type ReactEffectKind = "reactState" | "refSlots" | "subscriptions" | "timers" | "inFlightFetches"

/** Declarative summary supplied for opaque third-party hooks (e.g., useQuery, useForm). */
export interface HookSummary {
  /** Whether the hook is pure with respect to render-phase side effects. */
  readonly pureRender: boolean
  /** Closed effect domains touched by this hook. */
  readonly effects: readonly ReactEffectKind[]
  /** Whether invoking the hook violates rules-of-hooks if placed inside a branch. */
  readonly mustCallUnconditionally?: boolean
  /** Whether the hook returns a stable referential snapshot across renders. */
  readonly stableSnapshot?: boolean
  /** Whether the hook registers a resource that requires explicit cleanup. */
  readonly requiresCleanup?: boolean
  /** Optional description recorded in trust boundaries. */
  readonly reason?: string
}

/** Severity and diagnostic codes emitted by P11 React verification. */
export type ReactFindingCode =
  | "hook-slot-conditional"
  | "hook-slot-aliased-conditional"
  | "opaque-hook-unmodeled"
  | "batched-lost-update"
  | "missing-effect-dep"
  | "async-unmount-race"
  | "strictmode-resource-leak"
  | "effect-infinite-loop"
  | "effect-cycle-unresolved"
  | "use-ref-render-mutation"
  | "sync-store-unstable-snapshot"
  | "sync-store-opaque-selector"
  | "missing-context-provider"
  | "unstable-list-key"
  | "dynamic-tree-boundary"

export interface ReactFinding {
  readonly code: ReactFindingCode
  readonly severity: "error" | "warning" | "info" | "inconclusive"
  /** Whether cleanup detached the local state queue or only retired its effect. */
  readonly queue?: "detached" | "mounted"
  readonly component: string
  readonly fileName?: string
  readonly line: number
  readonly column?: number
  readonly message: string
  readonly level: ProofLevel
  readonly counterexample?: string
}

export type EffectTerminationLattice =
  | { readonly status: "proved"; readonly reason: "acyclic" | "ranking-function" | "fixed-point"; readonly level: ProofLevel; readonly witness?: string }
  | {
      readonly status: "fail"
      readonly reason: "bmc-counterexample"
      readonly level: "bounded-model-checked"
      readonly depth: number
      readonly cycle: readonly string[]
      readonly counterexample: string
    }
  | { readonly status: "inconclusive"; readonly reason: "unresolved-cycle"; readonly level: "bounded-model-checked" | "unverified"; readonly cycle: readonly string[] }

export interface ReactVerifyOptions {
  /** A rule subset may skip searches for disabled properties. */
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly fileName?: string
  readonly hookSummaries?: Readonly<Record<string, HookSummary>>
  readonly z3Path?: string
  readonly timeoutMs?: number
  /** Aggregate cells copied across symbolic branches per entry. Exhaustion is inconclusive. */
  readonly maxStateCells?: number
  readonly maxBmcDepth?: number
  readonly skipSmt?: boolean
  readonly signal?: AbortSignal
}

/** Obligations actually checked for a rule. An incomplete obligation cannot certify its rule. */
export interface ReactRuleCheck {
  readonly ruleId: string
  readonly level: ProofLevel
  readonly count: number
  readonly incomplete?: boolean
  readonly reasons?: readonly string[]
}

export interface ReactVerificationReport {
  /** Conditional response-order witnesses, with observable call arguments
   * and service assumptions. Replay with verifyReactResponseScenario. */
  readonly responseScenarios?: readonly import("./response-scenario").ReactResponseScenario[]
  /** Conditional counterexamples, directly replayable with verifyReactEffectScenario. */
  readonly effectScenarios?: readonly import("./effect-environment").ReactEffectScenario[]
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly component: string
  readonly proofLevel: ProofLevel
  readonly effectsUsed: readonly ReactEffectKind[]
  readonly termination: EffectTerminationLattice
  readonly checked: readonly ReactRuleCheck[]
  readonly findings: readonly ReactFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export interface ReactTreeComponentSource {
  readonly name: string
  readonly fileName?: string
  readonly source: string
}

export interface ReactTreeOptions {
  readonly rootComponent: string
  readonly components: readonly ReactTreeComponentSource[]
  readonly hookSummaries?: Readonly<Record<string, HookSummary>>
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly skipSmt?: boolean
}

export interface ReactTreeReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly rootComponent: string
  readonly proofLevel: ProofLevel
  readonly components: readonly ReactVerificationReport[]
  readonly checked: readonly ReactRuleCheck[]
  readonly findings: readonly ReactFinding[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}
