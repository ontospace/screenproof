// lemmascript-exempt(io-adapter): Type contracts for P5 runtime algebraic law checker and safe-integer/bigint currency guard.

/** Categories of algebraic UI laws checked by `checkAlgebraLaws`. */
export type AlgebraLawKind =
  | "undo-redo"
  | "optimistic-rollback"
  | "optimistic-confluence"
  | "collection-filter"
  | "collection-sort"
  | "collection-selection"
  | "collection-pagination"
  | "validation-schema"
  | "crdt-merge"
  | "currency-safe"

/** One algebraic law violation with concrete counterexample details. */
export interface AlgebraViolation {
  readonly law: AlgebraLawKind
  readonly name: string
  readonly message: string
  readonly counterexample?: string
}

/** Undo/Redo specification: `undo(do(s, a)) == s` and `redo(undo(do(s, a))) == do(s, a)`. */
export interface UndoRedoSpec<TState, TAction> {
  readonly name: string
  readonly states: readonly TState[]
  readonly actions: readonly TAction[]
  readonly apply: (state: TState, action: TAction) => TState
  readonly undo: (state: TState) => TState
  readonly redo: (state: TState) => TState
  readonly equals?: (a: TState, b: TState) => boolean
}

/** Optimistic rollback & confluence specification. */
export interface OptimisticSpec<TState, TOp> {
  readonly name: string
  readonly states: readonly TState[]
  readonly localOps: readonly TOp[]
  readonly remoteOps: readonly TOp[]
  readonly apply: (state: TState, op: TOp) => TState
  readonly rollback: (state: TState, op: TOp) => TState
  readonly equals?: (a: TState, b: TState) => boolean
}

/** Collection view conservation spec (filter / sort / selection / pagination). */
export interface CollectionViewSpec<TItem> {
  readonly name: string
  readonly items: readonly TItem[]
  readonly keyOf: (item: TItem) => string
  readonly filter?: (items: readonly TItem[]) => readonly TItem[]
  readonly sort?: (items: readonly TItem[]) => readonly TItem[]
  readonly select?: (items: readonly TItem[]) => readonly string[]
  readonly paginate?: (items: readonly TItem[], pageSize: number) => readonly (readonly TItem[])[]
  readonly pageSize?: number
}

/** Validation vs schema agreement spec. */
export interface ValidationSchemaSpec<TInput> {
  readonly name: string
  readonly samples: readonly TInput[]
  readonly validate: (input: TInput) => boolean
  readonly schemaAccepts: (input: TInput) => boolean
}

/** CRDT join-semilattice merge laws (commutativity, associativity, idempotence). */
export interface CrdtSpec<TReplica> {
  readonly name: string
  readonly replicas: readonly TReplica[]
  readonly merge: (a: TReplica, b: TReplica) => TReplica
  readonly equals?: (a: TReplica, b: TReplica) => boolean
}

/** Safe-integer / bigint currency check descriptor. */
export interface CurrencyCheckSpec {
  readonly name: string
  readonly values: readonly (number | bigint)[]
  readonly pairs?: readonly (readonly [number | bigint, "add" | "sub" | "mul", number | bigint])[]
}

/** Result of checking a single currency amount or operation. */
export interface CurrencyCheckResult {
  readonly ok: boolean
  readonly reason?: string
}

/** Aggregated P5 algebraic law test suite. */
export interface AlgebraLawSuite {
  readonly undoRedo?: readonly UndoRedoSpec<unknown, unknown>[]
  readonly optimistic?: readonly OptimisticSpec<unknown, unknown>[]
  readonly collections?: readonly CollectionViewSpec<unknown>[]
  readonly validationSchemas?: readonly ValidationSchemaSpec<unknown>[]
  readonly crdts?: readonly CrdtSpec<unknown>[]
  readonly currency?: readonly CurrencyCheckSpec[]
}

/** Aggregate result of `checkAlgebraLaws`. */
export interface AlgebraLawReport {
  readonly ok: boolean
  readonly checkedLaws: number
  readonly violations: readonly AlgebraViolation[]
}
