import { angularFlattenChecks } from "./reactive-flatten"
import { extractAngularSubscriptions } from "./reactive-lifecycle"
import { referenceCheckSites } from "../../verify/symbolic-reactive-reference"
import { previewReactiveCheck, reactiveSourceChecks, setReactiveCheck } from "../../verify/symbolic-reactive-analysis"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import { analyzeReactiveCycles, setReactiveCycleDecision } from "../../verify/symbolic-reactive-cycle"
import { lowerReactiveProgram } from "../../verify/symbolic-reactive-source"
// Browser-safe TypeScript AST extractor for Angular Signals, OnPush, and RxJS proof obligations.
import { lineOf, type TsModule, type TsSourceFile } from "../../verify/ast-utils"
import type { OnPushOp } from "./guards"
import { type CleanupBranchSpec, type PurityBranchSpec, type ReactiveEdge, type RxFlattenOp } from "../../verify/symbolic-reactive"

export type AngularRuleId =
  | "angular/subscription-lifecycle-leak"
  | "angular/computed-impure-write"
  | "angular/effect-signal-cycle"
  | "angular/onpush-inplace-mutation-bailout"
  | "angular/unbounded-mergemap-state-race"

export type AngularObligationKind = "subscription" | "computed" | "effect" | "onpush" | "flatten"

export interface AngularObligation {
  readonly ruleId: AngularRuleId
  readonly kind: AngularObligationKind
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly safe: boolean
  readonly detail: string
  readonly counterexample?: string
  readonly strategy?: string
  readonly signalName?: string
  readonly flattenOp?: RxFlattenOp
  readonly branches?: readonly PurityBranchSpec[]
  readonly cleanupBranches?: readonly CleanupBranchSpec[]
  readonly cycleGraph?: { readonly nodes: readonly string[]; readonly edges: readonly ReactiveEdge[]; readonly guards: readonly string[] }
  readonly onPushOps?: readonly OnPushOp[]
}
export interface AngularExtractionResult {
  readonly hasAngularImport: boolean
  readonly obligations: readonly AngularObligation[]
}
/** Fast candidate detection. Extraction resolves Angular imports by symbol. */
export const hasAngularImportCue = (code: string): boolean => code.includes("@angular/core") || code.includes("@angular/")

const extractEffectObligations = async (program: ReactiveProgram, sf: TsSourceFile, file: string): Promise<readonly AngularObligation[]> =>
  (await analyzeReactiveCycles(program)).map((site) => {
    const ob: AngularObligation = {
      ruleId: "angular/effect-signal-cycle",
      kind: "effect",
      file,
      line: lineOf(sf, site.callback.node),
      symbol: site.subject,
      safe: site.decision.status === "proved",
      detail: site.decision.detail,
      ...(site.decision.counterexample !== undefined ? { counterexample: site.decision.counterexample } : {}),
    }
    setReactiveCycleDecision(ob, site.decision, site.fixedPoint)
    return ob
  })

const extractComputedObligations = (program: ReactiveProgram, sf: TsSourceFile, file: string): readonly AngularObligation[] =>
  reactiveSourceChecks(program)
    .filter(({ check }) => check.kind === "purity")
    .map(({ site, check }) => {
      const preview = previewReactiveCheck(check)
      const ob: AngularObligation = {
        ruleId: "angular/computed-impure-write",
        kind: "computed",
        file,
        line: lineOf(sf, site.node),
        symbol: site.nodeName,
        safe: preview.safe,
        detail: preview.message,
      }
      setReactiveCheck(ob, check)
      return ob
    })

const extractOnPushObligations = async (program: ReactiveProgram, sf: TsSourceFile, file: string): Promise<readonly AngularObligation[]> =>
  (await referenceCheckSites(program)).map(({ node, subject, check }) => {
    const preview = previewReactiveCheck(check)
    const ob: AngularObligation = {
      ruleId: "angular/onpush-inplace-mutation-bailout",
      kind: "onpush",
      file,
      line: lineOf(sf, node),
      symbol: subject,
      safe: preview.safe,
      detail: preview.message,
    }
    setReactiveCheck(ob, check)
    return ob
  })

/** Extract formal Angular Signals, OnPush, and RxJS obligations from a parsed TypeScript/JS source file. */
export const extractAngularObligationsFromAst = async (ts: TsModule, sf: TsSourceFile, filePath: string): Promise<AngularExtractionResult> => {
  if (!hasAngularImportCue(sf.text)) return { hasAngularImport: false, obligations: [] }
  const program = await lowerReactiveProgram(ts, sf, "angular")
  return {
    hasAngularImport: true,
    obligations: [
      ...(await extractAngularSubscriptions(program, sf, filePath)),
      ...extractComputedObligations(program, sf, filePath),
      ...(await extractEffectObligations(program, sf, filePath)),
      ...(await extractOnPushObligations(program, sf, filePath)),
      ...(await angularFlattenChecks(program, sf, filePath)),
    ],
  }
}
