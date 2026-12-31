// lemmascript-exempt(io-adapter): Shared types for P11 deep idiomatic React verification and tree composition.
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
  readonly component: string
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly counterexample?: string
}

export type EffectTerminationLattice =
  | { readonly status: "proved"; readonly reason: "acyclic" | "ranking-function"; readonly level: ProofLevel; readonly witness?: string }
  | {
      readonly status: "fail"
      readonly reason: "bmc-counterexample"
      readonly level: "bounded-model-checked"
      readonly depth: number
      readonly cycle: readonly string[]
      readonly counterexample: string
    }
  | { readonly status: "inconclusive"; readonly reason: "unresolved-cycle"; readonly level: "bounded-model-checked"; readonly cycle: readonly string[] }

export interface ReactVerifyOptions {
  readonly fileName?: string
  readonly hookSummaries?: Readonly<Record<string, HookSummary>>
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly maxBmcDepth?: number
  readonly skipSmt?: boolean
}

export interface ReactVerificationReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly component: string
  readonly proofLevel: ProofLevel
  readonly effectsUsed: readonly ReactEffectKind[]
  readonly termination: EffectTerminationLattice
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
  readonly findings: readonly ReactFinding[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

/** Internal lowered representation of one setter call. */
export interface SetterCallInfo {
  readonly setter: string
  readonly stateName: string
  readonly line: number
  readonly isFunctional: boolean
  readonly argText: string
  readonly readsStateDirectly: boolean
  readonly blockKey: string
  readonly deltaStep?: number
  readonly asyncPointId?: string
  readonly guardedByCancel: boolean
  readonly guardVar?: string
  readonly insideEffectIndex?: number
  readonly guardCondition?: string
  readonly inLoopOrAsync?: boolean
}

/** Internal lowered representation of an async continuation point calling a setter. */
export interface AsyncContinuationInfo {
  readonly id: string
  readonly kind: "await" | "then"
  readonly line: number
  readonly setterCalls: readonly SetterCallInfo[]
  readonly guardedByCancel: boolean
  readonly effectIndex: number
}

/** Internal lowered representation of a resource acquired inside an effect. */
export interface EffectResourceInfo {
  readonly kind: "subscriptions" | "timers" | "inFlightFetches"
  readonly acquireApi: string
  readonly line: number
  readonly hasMatchingCleanup: boolean
  readonly detail: string
}

/** Internal lowered representation of one effect hook invocation. */
export interface EffectHookInfo {
  readonly index: number
  readonly hookName: "useEffect" | "useLayoutEffect"
  readonly line: number
  readonly hasDeps: boolean
  readonly deps: readonly string[]
  readonly depsIntentIgnore: readonly string[]
  readonly depsIntentMountOnly: boolean
  readonly capturedReactiveVars: readonly string[]
  readonly readsState: readonly string[]
  readonly writesState: readonly SetterCallInfo[]
  readonly resources: readonly EffectResourceInfo[]
  readonly asyncContinuations: readonly AsyncContinuationInfo[]
  readonly hasCleanupReturn: boolean
  readonly hasCancelFlagSetInCleanup: boolean
  readonly hasAbortInCleanup: boolean
  readonly rankingAnnotation?: string
}

/** Internal lowered representation of a JSX element occurrence. */
export interface JsxElementInfo {
  readonly tag: string
  readonly line: number
  readonly isProvider: boolean
  readonly contextName?: string
  readonly hasKey: boolean
  readonly keyIsIndex: boolean
  readonly keyExprText?: string
  readonly insideMap: boolean
  readonly isDynamicChildren: boolean
  readonly isLazy: boolean
  readonly parentIndex: number
  readonly index: number
}

/** Internal lowered representation of one `useSyncExternalStore` call. */
export interface SyncStoreInfo {
  readonly line: number
  readonly selectorExpr: string
  readonly allocatesFresh: boolean
  readonly usesOpaqueMemo: boolean
}

/** Complete lowered model for one React component. */
export interface LoweredReactComponent {
  readonly name: string
  readonly line: number
  readonly props: readonly string[]
  readonly stateVars: ReadonlyMap<string, string>
  readonly setterToState: ReadonlyMap<string, string>
  readonly refVars: ReadonlySet<string>
  readonly contextVars: readonly { readonly name: string; readonly contextName: string; readonly line: number }[]
  readonly effectsUsed: ReadonlySet<ReactEffectKind>
  readonly hookCalls: readonly { readonly name: string; readonly line: number; readonly conditional: boolean; readonly viaHelper?: string }[]
  readonly opaqueHooks: readonly { readonly name: string; readonly line: number }[]
  readonly setterCalls: readonly SetterCallInfo[]
  readonly effects: readonly EffectHookInfo[]
  readonly memoHooks: readonly {
    readonly name: "useMemo" | "useCallback"
    readonly line: number
    readonly hasDeps: boolean
    readonly deps: readonly string[]
    readonly depsIntentIgnore: readonly string[]
    readonly capturedReactiveVars: readonly string[]
  }[]
  readonly refMutationsInRender: readonly { readonly refName: string; readonly line: number; readonly viaHelper?: string }[]
  readonly syncStores: readonly SyncStoreInfo[]
  readonly jsxElements: readonly JsxElementInfo[]
  readonly hasDynamicChildren: boolean
  readonly hasLazyChild: boolean
}

/** Complete parsed module holding lowered components and helper metadata. */
export interface LoweredReactModule {
  readonly fileName: string
  readonly components: readonly LoweredReactComponent[]
  readonly unsupported: readonly string[]
}
