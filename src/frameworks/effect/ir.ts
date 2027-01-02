import type { EffectCommandConcurrency } from "../../effect/ui-types"

export type EffectBindingKind = "semaphore" | "queue" | "deferred" | "ref" | "fiber" | "stream"
export type EffectConcurrency = "sequential" | "unbounded" | number

export type EffectGuard =
  | { readonly kind: "literal"; readonly value: boolean }
  | { readonly kind: "input"; readonly name: string }
  | { readonly kind: "not"; readonly operand: EffectGuard }
  | { readonly kind: "and" | "or"; readonly left: EffectGuard; readonly right: EffectGuard }

export interface EffectLayer {
  readonly steps: readonly EffectStep[]
  readonly provides: readonly string[]
}

interface Position {
  readonly file?: string
  readonly line: number
  readonly op: string
}

/** Instructions for the Effect interpreter. Object references are lexical binding IDs; allocation belongs to execution. */
export type EffectStep = Position &
  (
    | { readonly kind: "fork"; readonly target?: string; readonly scoped: boolean; readonly daemon: boolean; readonly scopeHandle?: string; readonly inner?: readonly EffectStep[] }
    | { readonly kind: "interrupt" | "join"; readonly target?: string; readonly awaitOnly?: boolean }
    | {
        readonly kind: "acquireRelease"
        readonly resource: string
        readonly hasRelease: boolean
        readonly acquire?: readonly EffectStep[]
        readonly interruptibleAcquire?: boolean
        readonly release?: readonly EffectStep[]
      }
    | {
        readonly kind: "ensuring" | "addFinalizer" | "onInterrupt"
        readonly hasFinalizer?: boolean
        readonly hasHandler?: boolean
        readonly scopeHandle?: string
        readonly finalizer?: readonly EffectStep[]
        readonly inner?: readonly EffectStep[]
      }
    | { readonly kind: "scoped" | "gen"; readonly inner: readonly EffectStep[]; readonly scopeTarget?: string }
    | { readonly kind: "scopeGet"; readonly target?: string }
    | { readonly kind: "recover"; readonly inner: readonly EffectStep[]; readonly handlers: readonly { readonly tag?: string; readonly steps: readonly EffectStep[] }[] }
    | { readonly kind: "provide"; readonly layer: EffectLayer; readonly inner: readonly EffectStep[] }
    | { readonly kind: "switchMap"; readonly inner?: readonly EffectStep[]; readonly concurrency?: EffectConcurrency }
    | { readonly kind: "flatMap" | "map"; readonly concurrency?: EffectConcurrency; readonly inner?: readonly EffectStep[] }
    | { readonly kind: "semaphoreMake" | "semaphoreWithPermits"; readonly permits: number; readonly name?: string; readonly inner?: readonly EffectStep[] }
    | { readonly kind: "queueMake"; readonly strategy: "bounded" | "sliding" | "dropping" | "unbounded"; readonly capacity?: number; readonly name?: string }
    | { readonly kind: "queueOp"; readonly action: "offer" | "take" | "shutdown"; readonly name?: string }
    | { readonly kind: "deferredMake"; readonly name?: string }
    | { readonly kind: "refMake"; readonly name?: string; readonly primitive?: boolean }
    | { readonly kind: "primitiveSnapshot"; readonly reads: readonly string[] }
    | { readonly kind: "deferredOp"; readonly action: "succeed" | "fail" | "await" | "interrupt"; readonly name?: string; readonly errorTag?: string }
    | {
        readonly kind: "refOp"
        readonly action: "get" | "set" | "update" | "modify"
        readonly name?: string
        readonly atomic: boolean
        readonly fromRead?: string
        readonly fromReads?: readonly string[]
        readonly readsPrimitive?: boolean
        readonly writesPrimitive?: boolean
        readonly result?: string
      }
    | { readonly kind: "race" | "all"; readonly branches: readonly (readonly EffectStep[])[]; readonly concurrency?: EffectConcurrency; readonly settle?: "first" | "success" }
    | { readonly kind: "choice"; readonly alternatives: readonly (readonly EffectStep[])[] }
    | { readonly kind: "branch"; readonly guard?: EffectGuard; readonly thenSteps: readonly EffectStep[]; readonly elseSteps: readonly EffectStep[] }
    | {
        readonly kind: "streamSource"
        readonly sourceKind: "async" | "eventListener" | "readableStream" | "pubSub" | "iterable" | "queue" | "effect"
        readonly capacity?: number
        readonly count?: number
        readonly inner?: readonly EffectStep[]
        readonly mayFail?: boolean
        readonly failError?: { readonly tag?: string; readonly unresolvedExternalError?: string }
      }
    | { readonly kind: "streamBuffer"; readonly strategy: "bounded" | "sliding" | "dropping" | "unbounded"; readonly capacity?: number }
    | { readonly kind: "streamInterruptWhen"; readonly inner?: readonly EffectStep[] }
    | { readonly kind: "streamRun"; readonly mode: "drain" | "collect" | "forEach"; readonly consumer?: readonly EffectStep[]; readonly stream?: readonly EffectStep[] }
    | { readonly kind: "streamTransform"; readonly transform: "filter" | "take" | "changes" | "throttle" | "takeUntil"; readonly limit?: number; readonly retain?: boolean }
    | { readonly kind: "resource"; readonly action: "open" | "close"; readonly resource: string }
    | { readonly kind: "catchTag"; readonly tags: readonly string[] }
    | { readonly kind: "catchAll" }
    | { readonly kind: "fail"; readonly tag?: string; readonly unresolvedExternalError?: string }
    | { readonly kind: "serviceRequire" | "serviceProvide"; readonly service: string }
    | { readonly kind: "effectValue"; readonly booleanResult?: EffectGuard }
    | { readonly kind: "return" | "never" | "selfInterrupt" | "streamAwait" }
    | { readonly kind: "unknown" }
  )

export interface EffectPipeline {
  readonly id: string
  readonly kind: "command" | "stream" | "effect"
  readonly file: string
  readonly line: number
  readonly concurrency?: EffectCommandConcurrency
  readonly hasRunBoundary: boolean
  readonly isErrorHelper?: boolean
  readonly steps: readonly EffectStep[]
  readonly unsupportedOperators: readonly string[]
}

export const childStepLists = (step: EffectStep): readonly (readonly EffectStep[])[] => {
  switch (step.kind) {
    case "choice":
      return step.alternatives
    case "branch":
      return [step.thenSteps, step.elseSteps]
    case "all":
    case "race":
      return step.branches
    case "provide":
      return [step.layer.steps, step.inner]
    case "recover":
      return [step.inner, ...step.handlers.map((handler) => handler.steps)]
    case "ensuring":
    case "onInterrupt":
    case "addFinalizer":
      return [step.inner ?? [], step.finalizer ?? []]
    case "acquireRelease":
      return [step.acquire ?? [], step.release ?? []]
    case "streamRun":
      return [step.stream ?? [], step.consumer ?? []]
    default:
      return "inner" in step && step.inner !== undefined ? [step.inner] : []
  }
}

export const visitEffectSteps = (steps: readonly EffectStep[], visit: (step: EffectStep) => void): void => {
  for (const step of steps) {
    visit(step)
    for (const inner of childStepLists(step)) visitEffectSteps(inner, visit)
  }
}

export const collectUnsupportedOperators = (steps: readonly EffectStep[]): readonly string[] => {
  const operators = new Set<string>()
  visitEffectSteps(steps, (step) => {
    if (step.kind === "unknown") operators.add(step.op)
  })
  return [...operators]
}
