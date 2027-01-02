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
  /** Resolved module edges from the project snapshot. */
  readonly imports?: ReadonlyMap<string, string>
  readonly path: string
  readonly code: string
}

/** An optional per-arm audit. A reachable arm has a replayed input model.
 * Abstract feasibility is kept separate from a demonstrated execution. */
export type BranchEvidence = {
  readonly location: string
  readonly column: number
  readonly condition: string
  readonly arm: "then" | "else"
} & (
  | { readonly status: "inconclusive"; readonly reason: string; readonly abstractFeasible: boolean }
  | ({ readonly level: "smt-proved" | "static-ir-proved"; readonly queryDigests: readonly string[] } & (
      | { readonly status: "reachable"; readonly witness: readonly string[]; readonly premises?: readonly string[] }
      | { readonly status: "unreachable"; readonly premises?: readonly string[] }
    ))
)

/** Options controlling `runAutoProofs`. */
export interface AutoProofOptions {
  /** Snapshot reader for tsconfig and workspace metadata. Executable
   * modules must be present in the supplied source list. */
  readonly project?: Pick<import("../../kernel/types").ProjectSnapshot, "readFile">
  /** Optional exported calls. Only branchScenario results see the supplied module assumptions. */
  readonly branchScenario?: import("./float-scenario").BranchScenario
  readonly cache?: VcCache
  readonly skipSmt?: boolean
  readonly signal?: AbortSignal
  readonly onlyFiles?: ReadonlySet<string>
  readonly enabledRuleIds?: ReadonlySet<string>
  readonly astCache?: SharedAstCache
  readonly smtTimeoutMs?: number
  readonly includeTests?: boolean
  /** Audit both arms of every if, or restrict the audit to file:line locations. */
  readonly explainBranches?: true | ReadonlySet<string>
}

/** Result matching Screenproof's `FormalAuditResult` shape. */
export interface AutoProofResult {
  /** Conditional replay evidence, separate from the ordinary analysis. */
  readonly branchScenario?: import("./float-scenario").BranchScenarioResult
  readonly branches?: readonly BranchEvidence[]
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly coveredRuleIds: ReadonlySet<string>
}

export const MAX_SAFE_INT = 9007199254740991
export const MIN_SAFE_INT = -9007199254740991
