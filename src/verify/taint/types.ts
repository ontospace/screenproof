// Type definitions for P19 inter-procedural PII/Secret taint analysis.
import type { ProofLevel } from "../../receipt"
import type { SharedAstCache } from "../ast-utils"
import type { DeclassifierSpec, TaintSet, TaintSinkKind } from "./lattice"
import type { BoundParam } from "./sinks"

export interface SourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("../../lang/ts").SourceFile
}

export interface TaintAnalysisOptions {
  readonly declassifiers?: readonly DeclassifierSpec[]
  readonly sinkMaxRank?: Partial<Readonly<Record<TaintSinkKind, number>>>
  readonly customSourceNames?: readonly string[]
  readonly astCache?: SharedAstCache
}

export interface TaintFinding {
  readonly code: "taint-sink-leak" | "pre-submit-form-leak"
  readonly severity: "error"
  readonly sink: TaintSinkKind
  readonly sinkName: string
  readonly taint: TaintSet
  readonly location: string
  readonly message: string
  readonly trace: readonly string[]
}

export interface DeclassifiedFlow {
  readonly declassifier: string
  readonly auditRef: string
  readonly taint: TaintSet
  readonly location: string
}

export interface FunctionTaintSummary {
  readonly name: string
  readonly file: string
  readonly returnTaint: TaintSet
  readonly paramToReturn: readonly number[]
  readonly paramToSink: readonly { readonly paramIndex: number; readonly sink: TaintSinkKind; readonly sinkName: string }[]
}

export interface TaintReport {
  readonly obligations: number
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly TaintFinding[]
  readonly declassifiedFlows: readonly DeclassifiedFlow[]
  readonly functionSummaries: readonly FunctionTaintSummary[]
}

export interface FnRecord {
  readonly key: string
  readonly name: string
  readonly file: string
  readonly params: readonly string[]
  readonly boundParams: readonly BoundParam[]
  readonly node: import("../../lang/ts").FunctionLikeDeclarationBase
  readonly sf: import("../../lang/ts").SourceFile
  readonly preSubmitContext: boolean
  returnTaint: TaintSet
  paramToReturn: Set<number>
  paramToSink: Map<string, { paramIndex: number; sink: TaintSinkKind; sinkName: string }>
}

export interface EvalResult {
  readonly taint: TaintSet
  readonly params: Set<number>
  readonly declassified?: boolean
}
