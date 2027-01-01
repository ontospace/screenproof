// Type definitions for the zero-annotation automatic proof engine in src/verify/auto-proof.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import type { SharedAstCache } from "../ast-utils"
import type { VcCache } from "../cache"

/** All rule IDs emitted by the zero-annotation automatic proof engine. */
export const AUTO_PROOF_RULE_IDS = [
  "ts/div-by-zero",
  "ts/bounds-out-of-range",
  "ts/unsafe-non-null-assertion",
  "ts/non-termination",
  "ts/integer-overflow-nan",
  "ts/unreachable-or-assertion-fail",
] as const

export type AutoProofRuleId = (typeof AUTO_PROOF_RULE_IDS)[number]

/** In-memory source file passed to `runAutoProofs`. */
export interface AutoProofFile {
  readonly path: string
  readonly code: string
}

/** Closed/half-open numeric interval (`null` means unbounded). */
export interface NumericInterval {
  readonly min: number | null
  readonly max: number | null
}

/** Synthesized loop invariant and termination measure for a single loop statement. */
export interface LoopInvariant {
  readonly kind: "for-up" | "for-down" | "while-bound" | "while-two-pointer" | "while-shrink" | "generic"
  readonly line: number
  readonly column: number
  readonly indexVar: string
  readonly lowerBound?: string
  readonly upperBound?: string
  readonly upperInclusive?: boolean
  readonly lowerInclusive?: boolean
  readonly targetCollection?: string
  readonly step?: number
  readonly bodyMutated?: boolean
  readonly collectionMutated?: boolean
  readonly rankingExpr: string
  readonly isTerminating: boolean
  readonly nonTerminationReason?: string
}

/** Detected non-terminating recursion site. */
export interface RecursionIssue {
  readonly fnName: string
  readonly line: number
  readonly column: number
  readonly reason: string
}

/** Detected terminating recursive function with a structural or numeric decrease measure. */
export interface RecursionProof {
  readonly fnName: string
  readonly line: number
  readonly rankingExpr: string
}

/** Call site observed inside a function body for intra-module summary propagation. */
export interface CallSummary {
  readonly callee: string
  readonly line: number
  readonly column: number
  readonly args: readonly (number | string | boolean | null | "empty-array" | undefined)[]
}

/** Lightweight Houdini / abstract-interpretation summary inferred for a function. */
export interface FunctionSummary {
  readonly name: string
  readonly line: number
  readonly filePath: string
  readonly isExported: boolean
  readonly params: readonly string[]
  readonly paramNonNullGuards: ReadonlySet<string>
  readonly paramNonZeroGuards: ReadonlySet<string>
  readonly paramNonEmptyGuards: ReadonlySet<string>
  readonly dividesByParams: ReadonlySet<string>
  readonly indexesZeroParams: ReadonlySet<string>
  readonly returnsNonNull: boolean
  readonly returnsNonNegative: boolean
  readonly returnInterval?: NumericInterval
  readonly constantReturn?: number | string | boolean | null
  readonly alwaysThrows: boolean
  readonly calls: readonly CallSummary[]
}

/** Options controlling `runAutoProofs`. */
export interface AutoProofOptions {
  readonly cache?: VcCache
  readonly skipSmt?: boolean
  readonly signal?: AbortSignal
  readonly onlyFiles?: ReadonlySet<string>
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly astCache?: SharedAstCache
  readonly smtTimeoutMs?: number
  readonly includeTests?: boolean
}

/** Result matching Screenproof's `FormalAuditResult` shape. */
export interface AutoProofResult {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly coveredRuleIds: ReadonlySet<string>
}

export const MAX_SAFE_INT = 9007199254740991
export const MIN_SAFE_INT = -9007199254740991
