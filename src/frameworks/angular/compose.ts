// Batched Bayleaf composer checking Angular obligations with symbolic reactive-graph, cleanup, purity, and async-race methods.
import type { ProofLevel } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import {
  emitAsyncRaceMethod,
  emitCleanupBalanceMethod,
  emitPurityCfgMethod,
  emitReactiveCycleMethod,
  formatReactiveCounterexample,
  type ReactiveCeContext,
  type ReactiveEdge,
} from "../../verify/symbolic-reactive"
import { indexBayleafMembers, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { AngularObligation, AngularObligationKind } from "./extract"

export type AngularComposeOptions = FrameworkComposeOptions

export interface AngularVerifiedObligation {
  readonly obligation: AngularObligation
  readonly memberName: string
  readonly verified: boolean
  readonly outcome: "proved" | "refuted" | "unverified"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
}

export interface AngularBatchComposeResult {
  readonly kernelResult?: ComposeKernelResult
  readonly verified: readonly AngularVerifiedObligation[]
}

const subMethod = (name: string, ob: AngularObligation): string =>
  emitCleanupBalanceMethod({
    id: name,
    resource: ob.symbol,
    branches: ob.cleanupBranches ?? [{ label: ob.strategy ?? ob.symbol, acquires: true, disposes: ob.safe }],
  })

const computedMethod = (name: string, ob: AngularObligation): string =>
  emitPurityCfgMethod({
    id: name,
    subject: ob.signalName ?? ob.symbol,
    branches: ob.branches ?? [{ label: "computed", reads: 1, writes: ob.safe ? 0 : 1 }],
  })

const effectMethod = (name: string, ob: AngularObligation): string => {
  const sig = ob.signalName ?? ob.symbol
  const edges: readonly ReactiveEdge[] = ob.safe
    ? ob.strategy === "guarded"
      ? [{ from: sig, to: sig, guarded: true }]
      : [{ from: sig, to: `${sig}_out`, guarded: false }]
    : [{ from: sig, to: sig, guarded: false }]
  return emitReactiveCycleMethod({ id: name, nodes: [sig], edges, guards: ob.safe && ob.strategy === "guarded" ? [sig] : [] })
}

const onPushMethod = (name: string, ob: AngularObligation): string => {
  const ops = ob.onPushOps !== undefined && ob.onPushOps.length > 0 ? ob.onPushOps : [ob.safe ? "replace-ref" : "mutate-in-place"]
  const replay = ops.map((op) => (op === "replace-ref" ? "    cur := ReplaceRef(cur, cur.refId + 1);" : "    cur := MutateInPlace(cur);"))
  return [
    `  method ${name}(slot: InputSlot) returns (synced: bool)`,
    "    requires slot.renderedVersion == slot.contentVersion",
    "    ensures synced",
    "  {",
    "    var prevRef := slot.refId;",
    "    var cur := slot;",
    ...replay,
    "    cur := RunChangeDetection(OnPushCD, prevRef, cur);",
    "    synced := cur.renderedVersion == cur.contentVersion;",
    "  }",
  ].join("\n")
}

const flattenMethod = (name: string, ob: AngularObligation): string => {
  const isSwitch = ob.strategy === "switchMap"
  const isExhaust = ob.strategy === "exhaustMap"
  const isConcat = ob.strategy === "concatMap"
  const flattenOp = ob.flattenOp ?? (isSwitch ? "SwitchMap" : isExhaust ? "ExhaustMap" : isConcat ? "ConcatMap" : "MergeMap")
  return emitAsyncRaceMethod({
    id: name,
    writeTarget: ob.symbol,
    awaitCount: 1,
    hasCleanup: ob.safe && isSwitch,
    hasAbortCheck: false,
    hasEpochCheck: ob.safe && (isExhaust || isConcat),
    flattenOp,
  })
}

const MEMBER_BUILDERS: Readonly<Record<AngularObligationKind, (name: string, ob: AngularObligation) => string>> = {
  subscription: subMethod,
  computed: computedMethod,
  effect: effectMethod,
  onpush: onPushMethod,
  flatten: flattenMethod,
}

const memberNameFor = (idx: number, ob: AngularObligation): string => `Ob${idx}_${ob.kind}`

/** Build a single batched Dafny module checking all extracted Angular obligations against `AngularSignalsRxKernel`. */
export const buildAngularBatchModule = (moduleName: string, obligations: readonly AngularObligation[]): string => {
  const members = obligations.map((ob, idx) => MEMBER_BUILDERS[ob.kind](memberNameFor(idx, ob), ob)).join("\n\n")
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

const mapMemberOutcomes = (moduleName: string, obligations: readonly AngularObligation[], res: ComposeKernelResult): readonly AngularVerifiedObligation[] => {
  const byName = indexBayleafMembers(res.members)
  return obligations.map((ob, idx) => {
    const shortName = memberNameFor(idx, ob)
    const member = byName.get(`${moduleName}.${shortName}`) ?? byName.get(shortName)
    const outcome = outcomeFromMember(member)
    const proofLevel: ProofLevel = outcome === "proved" || outcome === "refuted" ? "smt-proved" : "static-ir-proved"
    const ce = ob.kind !== "onpush" && outcome === "refuted" ? formatReactiveCounterexample(member?.counterexample, ceContextFor(ob)) : ob.counterexample
    return {
      obligation: ob,
      memberName: `${moduleName}.${shortName}`,
      verified: outcome === "proved",
      outcome,
      proofLevel,
      ...optCounterexample(ce),
    }
  })
}

/** Verify all extracted Angular obligations for a project in ONE batched `proveAgainstFrameworkKernel` call. */
export const verifyAngularBatchWithBayleaf = async (obligations: readonly AngularObligation[], opts: AngularComposeOptions = {}): Promise<AngularBatchComposeResult> => {
  if (obligations.length === 0) return { verified: [] }
  const moduleName = "AngularBatchCheck"
  const userModuleSource = buildAngularBatchModule(moduleName, obligations)
  const kernelResult = await runFrameworkKernel("angular/SignalsRxKernel", moduleName, userModuleSource, "angular/SignalsRxKernel", opts)
  return { kernelResult, verified: mapMemberOutcomes(moduleName, obligations, kernelResult) }
}
