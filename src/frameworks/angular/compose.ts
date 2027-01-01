import { decideAngularFlatten, hasAngularFlattenKernel } from "./reactive-flatten"
import { decideReactiveObligation } from "../../verify/symbolic-reactive-analysis"
// Batched Bayleaf composer checking Angular obligations with symbolic reactive-graph, cleanup, purity, and async-race methods.
import type { ProofLevel } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { emitAsyncRaceMethod, formatReactiveCounterexample, type ReactiveCeContext } from "../../verify/symbolic-reactive"
import { indexBayleafMembers, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { AngularObligation, AngularObligationKind } from "./extract"

export type AngularComposeOptions = FrameworkComposeOptions & { readonly skipSmt?: boolean }

export interface AngularVerifiedObligation {
  readonly obligation: AngularObligation
  readonly memberName: string
  readonly verified: boolean
  readonly outcome: "proved" | "refuted" | "unverified"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
  readonly verifiedDetail?: string
}

export interface AngularBatchComposeResult {
  readonly kernelResult?: ComposeKernelResult
  readonly verified: readonly AngularVerifiedObligation[]
}

const flattenMethod = (name: string, ob: AngularObligation): string | undefined => {
  const flattenOp = ob.flattenOp
  if (flattenOp === undefined || !hasAngularFlattenKernel(ob)) return undefined
  const isSwitch = flattenOp === "SwitchMap"
  const isExhaust = flattenOp === "ExhaustMap"
  const isConcat = flattenOp === "ConcatMap"
  return emitAsyncRaceMethod({
    id: name,
    writeTarget: ob.symbol,
    awaitCount: 1,
    hasCleanup: isSwitch,
    hasAbortCheck: false,
    hasEpochCheck: isExhaust || isConcat,
    flattenOp,
  })
}

const MEMBER_BUILDERS: Readonly<Record<AngularObligationKind, (name: string, ob: AngularObligation) => string | undefined>> = {
  subscription: () => undefined,
  computed: () => undefined,
  effect: () => undefined,
  onpush: () => undefined,
  flatten: flattenMethod,
}

const memberNameFor = (idx: number, ob: AngularObligation): string => `Ob${idx}_${ob.kind}`

/** Build a single batched Dafny module checking all extracted Angular obligations against `AngularSignalsRxKernel`. */
export const buildAngularBatchModule = (moduleName: string, obligations: readonly AngularObligation[]): string => {
  const members = obligations
    .map((ob, idx) => MEMBER_BUILDERS[ob.kind](memberNameFor(idx, ob), ob))
    .filter((m): m is string => m !== undefined)
    .join("\n\n")
  return `module ${moduleName} {\n  import opened AngularSignalsRxKernel\n\n${members}\n}\n`
}

const outcomeFromMember = (member: BayleafMemberOutcome | undefined): AngularVerifiedObligation["outcome"] => {
  if (member === undefined) return "unverified"
  if (member.outcome === "Correct") return "proved"
  return member.outcome === "Errors" ? "refuted" : "unverified"
}

const ceContextFor = (ob: AngularObligation): ReactiveCeContext => {
  const kind: ReactiveCeContext["kind"] = ob.kind === "subscription" ? "cleanup" : ob.kind === "computed" ? "purity" : ob.kind === "flatten" ? "async-race" : "cycle"
  const branchLabels = ob.kind === "computed" ? ob.branches?.map((b) => b.label) : ob.kind === "subscription" ? ob.cleanupBranches?.map((b) => b.label) : undefined
  return { kind, subject: ob.signalName ?? ob.symbol, ...(branchLabels !== undefined ? { branchLabels } : {}), fallback: ob.counterexample ?? ob.detail }
}

const mapMemberOutcomes = async (
  moduleName: string,
  obligations: readonly AngularObligation[],
  res: ComposeKernelResult | undefined,
  opts: AngularComposeOptions
): Promise<readonly AngularVerifiedObligation[]> => {
  const byName = indexBayleafMembers(res?.members ?? [])
  return Promise.all(
    obligations.map(async (ob, idx) => {
      const shortName = memberNameFor(idx, ob)
      const member = byName.get(`${moduleName}.${shortName}`) ?? byName.get(shortName)
      const cycle = (await decideReactiveObligation(ob, ob.ruleId, opts)) ?? (ob.kind === "flatten" ? await decideAngularFlatten(ob, outcomeFromMember(member), opts) : undefined)
      const outcome = cycle?.status === "unknown" ? "unverified" : (cycle?.status ?? outcomeFromMember(member))
      const proofLevel: ProofLevel = cycle?.level ?? (outcome === "unverified" ? "unverified" : "smt-proved")
      const ce =
        cycle?.counterexample ??
        (outcome === "refuted" ? (ob.kind !== "onpush" ? formatReactiveCounterexample(member?.counterexample, ceContextFor(ob)) : ob.counterexample) : undefined)
      return {
        obligation: ob,
        memberName: `${moduleName}.${shortName}`,
        verified: outcome === "proved",
        outcome,
        proofLevel,
        ...(cycle !== undefined ? { verifiedDetail: cycle.detail } : {}),
        ...optCounterexample(ce),
      }
    })
  )
}

/** Verify all extracted Angular obligations for a project in ONE batched `proveAgainstFrameworkKernel` call. */
export const verifyAngularBatchWithBayleaf = async (obligations: readonly AngularObligation[], opts: AngularComposeOptions = {}): Promise<AngularBatchComposeResult> => {
  if (obligations.length === 0) return { verified: [] }
  const moduleName = "AngularBatchCheck"
  const userModuleSource = buildAngularBatchModule(moduleName, obligations)
  const kernelResult =
    !opts.skipSmt && obligations.some((ob, i) => MEMBER_BUILDERS[ob.kind](memberNameFor(i, ob), ob) !== undefined)
      ? await runFrameworkKernel("angular/SignalsRxKernel", moduleName, userModuleSource, "angular/unbounded-mergemap-state-race", opts)
      : undefined
  return { ...(kernelResult !== undefined ? { kernelResult } : {}), verified: await mapMemberOutcomes(moduleName, obligations, kernelResult, opts) }
}
