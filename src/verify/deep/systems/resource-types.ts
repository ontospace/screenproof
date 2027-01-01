import type { EngineReceipt, ProofLevel, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import type { TsSourceFile } from "../../ast-utils"
import type { VcCache } from "../../cache"
import type { ResolveWorkerSource } from "./resource-shared-buffer"

export type ResourceTypestateFindingCode =
  | "resource-leak-early-return"
  | "resource-leak-throw-path"
  | "resource-leak-missing-cleanup"
  | "resource-leak-use-effect"
  | "transferable-use-after-detach"
  | "sab-wait-on-main-thread"
  | "sab-non-atomic-shared-write"

export interface ResourceTypestateFinding {
  readonly code: ResourceTypestateFindingCode
  readonly severity: "error" | "warning"
  readonly level: ProofLevel
  readonly line: number
  readonly resource: string
  readonly message: string
  readonly counterexample?: string
  readonly path?: readonly string[]
}

export interface ResourceTypestateInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly isWorker?: boolean
  readonly resolveWorkerSource?: ResolveWorkerSource
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface ResourceTypestateReport {
  readonly ok: boolean
  readonly checked: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly ResourceTypestateFinding[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}
