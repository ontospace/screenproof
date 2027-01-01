// Frame-budget cost model types, defaults, and SMT query builders.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import type { SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"

type TsSourceFile = import("../../../lang/ts").SourceFile

/** Configurable per-operation cost weights (milliseconds) for frame-budget projection. */
export interface FrameCostModel {
  readonly baseScriptMs: number
  readonly loopIterationMs: number
  readonly nestedLoopIterationMs: number
  readonly layoutReflowMs: number
  readonly paintPerMutationMs: number
  readonly jsonParseMs: number
  readonly storageAccessMs: number
  readonly querySelectorAllMs: number
  readonly setStateMs: number
}

/** Default calibrated 60Hz/120Hz frame cost weights (milliseconds). */
export const DEFAULT_FRAME_COST_MODEL: FrameCostModel = {
  baseScriptMs: 0.5,
  loopIterationMs: 0.01,
  nestedLoopIterationMs: 0.03,
  layoutReflowMs: 0.35,
  paintPerMutationMs: 0.05,
  jsonParseMs: 0.8,
  storageAccessMs: 0.4,
  querySelectorAllMs: 0.6,
  setStateMs: 1.2,
}

/** Options controlling `analyzeFrameBudget`. */
export interface FrameBudgetOptions {
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  /** Target frame budget in milliseconds (default `16.67` for 60Hz; pass `8.33` for 120Hz). */
  readonly budgetMs?: number
  /** Target refresh rate shortcut (`60` => `16.67ms`, `120` => `8.33ms`). */
  readonly targetFps?: 60 | 120
  /** Upper bound on item count `N` checked against the budget (default `1000`). */
  readonly maxItems?: number
  /** Optional custom cost model overrides. */
  readonly costModel?: Partial<FrameCostModel>
  /** Optional explicit `z3` binary path. */
  readonly z3Path?: string
  /** Timeout per Z3 query in milliseconds (defaults to `DEFAULT_SOLVER_TIMEOUT_MS` via `runZ3Smt2`). */
  readonly timeoutMs?: number
  /** Optional VC cache shared across verification calls. */
  readonly cache?: VcCache
  /** Optional AbortSignal for cancelling Z3 queries. */
  readonly signal?: AbortSignal
}

/** Symbolic frame-time breakdown extracted for one hot execution scope. */
export interface FrameBudgetHotspot {
  readonly kind: "raf" | "event-handler" | "useLayoutEffect" | "render"
  readonly name: string
  readonly line: number
  readonly nestedLoopCount: number
  readonly reflowConst: number
  readonly reflowLinear: number
  readonly blockerTerms: readonly string[]
  readonly baseMs: number
  readonly linearMsPerItem: number
  readonly quadMsPerItemSq: number
  readonly traceAtItems?: number
  readonly tracedFrameMs?: number
}

/** Structured finding emitted when Z3 proves a frame budget violation at `N*`. */
export interface FrameBudgetFinding {
  readonly code: "frame-budget-exceeded" | "nested-loop-hot-path" | "sync-blocker-hot-path"
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly hotspot: string
  readonly thresholdN?: number
  readonly projectedFrameMs?: number
  readonly budgetMs: number
  readonly breakdown?: { readonly scriptMs: number; readonly reflowMs: number; readonly paintMs: number }
  readonly message: string
  readonly level: ProofLevel
  readonly witness?: string
}

/** Structured report returned by `analyzeFrameBudget`. */
export interface FrameBudgetReport {
  readonly ok: boolean
  readonly file: string
  readonly budgetMs: number
  readonly maxItems: number
  readonly proofLevel: ProofLevel
  readonly solverStatus: "unsat" | "sat" | "unavailable" | "unknown" | "timeout"
  readonly thresholdN?: number
  readonly projectedAtThresholdMs?: number
  readonly smtQuery?: string
  readonly hotspots: readonly FrameBudgetHotspot[]
  readonly findings: readonly FrameBudgetFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly incomplete?: readonly string[]
}

export const FRAME_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Calibrated operation cost weights",
    reason:
      "Z3 QF_LRA checks exact decimal operation costs for reachable paths in the modeled browser tasks and item-count domain. These weights estimate the cost of modeled operations.",
    mitigation: "Calibrate costModel from real profiles or confirm frame timings via auditPageJank.",
  },
]
