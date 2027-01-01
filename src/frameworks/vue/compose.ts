// Batches Vue 3 reactivity obligations into one Bayleaf verification call with symbolic reactive-graph & async-race methods.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import {
  emitAsyncBoundaryMethod,
  emitAsyncRaceMethod,
  emitPurityCfgMethod,
  emitReactiveCycleMethod,
  formatReactiveCounterexample,
  type ReactiveCeContext,
} from "../../verify/symbolic-reactive"
import { pickFrameworkCounterexample } from "../ce-clean"
import { findBayleafMember, formatFailureMessage, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { VueObligation, VueRuleId } from "./extract"

export type VueComposeOptions = FrameworkComposeOptions

export interface VueKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}

const RULE_TAGS: Readonly<Record<VueRuleId, string>> = {
  "vue/reactive-destructure-loss": "Destructure",
  "vue/watch-effect-async-tracking-loss": "AsyncTrack",
  "vue/watch-async-stale-race": "AsyncRace",
  "vue/watch-cycle-divergence": "Cycle",
  "vue/computed-impure-write": "Computed",
}

const lemmaNameFor = (ob: VueObligation, idx: number): string => `Obl_${idx}_${RULE_TAGS[ob.ruleId]}`

const buildDestructureMethod = (name: string, ob: VueObligation): string => {
  const steps = ob.symbolic?.kind === "destructure" ? ob.symbolic.steps : [{ isStore: false, usesRefHelper: ob.safe }]
  const replay = steps.map((s) => (s.isStore ? `    b := DestructureStore(${s.usesRefHelper});` : `    b := DestructureBinding(b, ${s.usesRefHelper});`))
  return [
    `  method ${name}(v0: int, v1: int) returns (tracked: bool, observed: int)`,
    "    requires v0 != v1",
    "    ensures tracked && observed == v1",
    "  {",
    "    var b: BindingKind := ReactiveProxy;",
    ...replay,
    "    tracked := TracksUpdates(b);",
    "    observed := ReadObservedVersion(b, v0, v1);",
    "  }",
  ].join("\n")
}

const buildSymbolicMember = (name: string, ob: VueObligation): string => {
  const sym = ob.symbolic
  if (sym?.kind === "cycle") return emitReactiveCycleMethod({ id: name, nodes: sym.nodes, edges: sym.edges, guards: sym.guards })
  if (sym?.kind === "async-race") {
    return emitAsyncRaceMethod({
      id: name,
      writeTarget: ob.subject,
      awaitCount: sym.awaitCount,
      hasCleanup: sym.hasCleanup,
      hasAbortCheck: sym.hasAbortCheck,
      hasEpochCheck: sym.hasEpochCheck,
    })
  }
  if (sym?.kind === "async-boundary") return emitAsyncBoundaryMethod({ id: name, subject: ob.subject, branches: sym.branches })
  if (sym?.kind === "purity") return emitPurityCfgMethod({ id: name, subject: ob.subject, branches: sym.branches })
  if (ob.ruleId === "vue/watch-cycle-divergence") {
    return emitReactiveCycleMethod({
      id: name,
      nodes: [ob.subject],
      edges: ob.safe ? [{ from: ob.subject, to: `${ob.subject}_out`, guarded: true }] : [{ from: ob.subject, to: ob.subject, guarded: false }],
    })
  }
  if (ob.ruleId === "vue/watch-async-stale-race") {
    return emitAsyncRaceMethod({ id: name, writeTarget: ob.subject, awaitCount: 1, hasCleanup: ob.safe, hasAbortCheck: ob.safe, hasEpochCheck: false })
  }
  if (ob.ruleId === "vue/watch-effect-async-tracking-loss") {
    return emitAsyncBoundaryMethod({
      id: name,
      subject: ob.subject,
      branches: [{ label: ob.subject, preAwaitReads: 1, postAwaitReads: ob.safe ? 0 : 1, postAwaitCleanup: false }],
    })
  }
  return emitPurityCfgMethod({
    id: name,
    subject: ob.subject,
    branches: [{ label: "getter", reads: 1, writes: ob.safe ? 0 : 1, ...(!ob.safe ? { writeTarget: ob.subject } : {}) }],
  })
}

const buildMember = (ob: VueObligation, idx: number): string => {
  const name = lemmaNameFor(ob, idx)
  return ob.ruleId === "vue/reactive-destructure-loss" ? buildDestructureMethod(name, ob) : buildSymbolicMember(name, ob)
}

/** Build a single batched Dafny module checking all Vue obligations against `VueReactivityKernel`. */
export const buildVueBatchModule = (moduleName: string, obligations: readonly VueObligation[]): string => {
  const body = obligations.map((ob, idx) => buildMember(ob, idx)).join("\n\n")
  return `module ${moduleName} {\n  import opened VueReactivityKernel\n\n${body}\n}\n`
}

const ceContextFor = (ob: VueObligation): ReactiveCeContext => {
  const kind: ReactiveCeContext["kind"] =
    ob.ruleId === "vue/watch-async-stale-race"
      ? "async-race"
      : ob.ruleId === "vue/watch-effect-async-tracking-loss"
        ? "async-boundary"
        : ob.ruleId === "vue/computed-impure-write"
          ? "purity"
          : "cycle"
  const branchLabels = ob.symbolic?.kind === "purity" || ob.symbolic?.kind === "async-boundary" ? ob.symbolic.branches.map((b) => b.label) : undefined
  return { kind, subject: ob.subject, ...(branchLabels !== undefined ? { branchLabels } : {}), fallback: ob.counterexample ?? ob.message }
}

const cleanCounterexample = (ob: VueObligation, member: BayleafMemberOutcome | undefined): string | undefined => {
  if (ob.ruleId !== "vue/reactive-destructure-loss") return formatReactiveCounterexample(member?.counterexample, ceContextFor(ob))
  return pickFrameworkCounterexample(member?.counterexample, ob.counterexample)
}

const proofLevelFor = (_ob: VueObligation, member: BayleafMemberOutcome | undefined): ProofLevel =>
  member?.outcome === "Correct" || member?.outcome === "Errors" ? "smt-proved" : "static-ir-proved"

const pushSafeOutcome = (ob: VueObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  const level = proofLevelFor(ob, member)
  if (member?.outcome === "Correct") {
    proved.push({
      subject: ob.ruleId,
      property: ob.message,
      level,
      detail:
        level === "smt-proved" ? "AST/CFG obligation verified by Bayleaf + Z3 against vue/ReactivityKernel." : "AST obligation checked against vue/ReactivityKernel specification.",
    })
    return
  }
  if (member?.outcome === "Errors") {
    const ce = cleanCounterexample(ob, member)
    findings.push({
      severity: "error",
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(ob.message, ce),
      level,
      ...optCounterexample(ce),
    })
  }
}

const pushBugOutcome = (ob: VueObligation, member: BayleafMemberOutcome | undefined, findings: ReceiptFinding[]): void => {
  const ce = cleanCounterexample(ob, member)
  const level = proofLevelFor(ob, member)
  findings.push({
    severity: "error",
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: formatFailureMessage(ob.message, ce),
    level,
    ...optCounterexample(ce),
  })
}

const recordMember = (ob: VueObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (ob.safe) pushSafeOutcome(ob, member, proved, findings)
  else pushBugOutcome(ob, member, findings)
}

/** Verify all extracted Vue 3 reactivity obligations in ONE batched Bayleaf kernel call. */
export const verifyVueObligationsWithBayleaf = async (obligations: readonly VueObligation[], opts: VueComposeOptions = {}): Promise<VueKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "VueProjectObligations"
  const result = await runFrameworkKernel("vue/ReactivityKernel", userModuleName, buildVueBatchModule(userModuleName, obligations), "vue/reactivity-kernel", opts)
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findBayleafMember(result.members, lemmaNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
