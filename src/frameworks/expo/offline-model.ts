import type { ConditionTest, RouteCondition } from "../../check/routing/condition"

export type ExpoOfflineQueueOp = "enqueue" | "retry" | "commit" | "rollback"

export type OfflineKey =
  | { readonly kind: "input"; readonly id: string; readonly label: string; readonly sample?: string }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "missing" }

export interface OfflineRollback {
  readonly kind: "rollback"
  readonly queryKey: string
  readonly cacheInitiallyAbsent?: boolean
  readonly guard: RouteCondition
  readonly operation:
    | { readonly kind: "restore"; readonly snapshotKey: string }
    | { readonly kind: "filter"; readonly keep: RouteCondition; readonly matchesFailed: ConditionTest }
    | { readonly kind: "identity" }
  readonly location: string
}

export interface OfflineRetry {
  readonly kind: "retry"
  readonly endpoint: string
  readonly guard: RouteCondition
  readonly first: OfflineKey
  readonly retry: OfflineKey
  readonly location: string
}

export interface OfflineJournal {
  readonly kind: "journal"
  readonly guard: RouteCondition
  readonly location: string
  readonly queueKey: string
  readonly queueLayout: readonly ("prior" | "queued")[]
  readonly writes: readonly {
    readonly key: string
    readonly data: "queue" | "old-queue" | "empty"
    readonly awaited: boolean
  }[]
  readonly reads: readonly {
    readonly key: string
    readonly decoded: boolean
    readonly awaited: boolean
  }[]
}

export type OfflineObligation = OfflineRollback | OfflineRetry | OfflineJournal

export interface ExpoOfflineSyncInput {
  readonly name: string
  /** Direct API model configuration. Source verification uses operation-level obligations. */
  readonly rollbackMode?: "per-id" | "wholesale"
  readonly idempotencyKeyStable?: boolean
  readonly persistsLog?: boolean
  readonly queueOps?: readonly ExpoOfflineQueueOp[]
  readonly storageBackend?: string
  readonly obligations?: readonly OfflineObligation[]
  readonly extractionIssues?: readonly string[]
  readonly file?: string
}
