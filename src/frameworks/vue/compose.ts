import { decideReactiveObligation } from "../../verify/symbolic-reactive-analysis"
// Batches Vue 3 reactivity obligations into one Bayleaf verification call with symbolic reactive-graph & async-race methods.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { formatReactiveCounterexample, type ReactiveCeContext } from "../../verify/symbolic-reactive"
import { pickFrameworkCounterexample } from "../ce-clean"
import { findBayleafMember, formatFailureMessage, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { VueObligation, VueRuleId } from "./extract"

export type VueComposeOptions = FrameworkComposeOptions & { readonly skipSmt?: boolean }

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

const buildDestructureMethod = (name: string, ob: VueObligation): string | undefined => {
  if (ob.symbolic?.kind !== "destructure" || ob.symbolic.steps.length === 0) return undefined
  const steps = ob.symbolic.steps
  const replay = steps.map((s) => (s.isStore ? `    b := DestructureStore(${s.usesRefHelper});` : `    b := DestructureBinding(b, ${s.usesRefHelper});`))
  const scope = ob.symbolic.lifetime ?? "retained"
  // Model a replacement between two observations. Invocation-local
  // bindings are re-created. Reactive callbacks can only re-run when
  // the read subscribed their effect to the mutation.
  const source = scope === "tracked" ? "ReactiveProxy" : "b"
  const subscription = scope === "invocation" ? "initial" : `TrackRead(initial, 1, 0, ${source})`
  const activation =
    scope === "tracked" ? "if 1 in updated.notified then InitProxyStore(updated.target) else updated" : scope === "invocation" ? "InitProxyStore(updated.target)" : "updated"
  return [
    `  method ${name}(v0: int, v1: int) returns (observed: int)`,
    "    requires v0 != v1",
    "    ensures observed == v1",
    "  {",
    "    var b: BindingKind := ReactiveProxy;",
    ...replay,
    "    var initial := InitProxyStore(map[0 := v0]);",
    `    var subscribed := ${subscription};`,
    "    var updated := MutateTarget(subscribed, 0, v1);",
    ...(scope === "invocation" ? [] : ["    assert 1 in updated.notified;"]),
    `    var current := ${activation};`,
    "    observed := ReadBinding(current, 0, b);",
    "  }",
  ].join("\n")
}

const buildMember = (ob: VueObligation, idx: number): string | undefined =>
  ob.ruleId === "vue/reactive-destructure-loss" ? buildDestructureMethod(lemmaNameFor(ob, idx), ob) : undefined

/** Build a single batched Dafny module checking all Vue obligations against `VueReactivityKernel`. */
export const buildVueBatchModule = (moduleName: string, obligations: readonly VueObligation[]): string => {
  const body = obligations
    .map((ob, idx) => buildMember(ob, idx))
    .filter((m): m is string => m !== undefined)
    .join("\n\n")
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

const bindingDetail = (ob: VueObligation): string => {
  if (ob.symbolic?.kind === "destructure") {
    if (ob.symbolic.lifetime === "invocation")
      return "Each new invocation reads the replacement value at binding time. Later asynchronous uses of that snapshot are outside this claim."
    if (ob.symbolic.lifetime === "tracked") return "The proxy read subscribes its effect. A replacement notifies the effect and its next evaluation reads the new value."
    return "The retained reference observes the current proxy value after replacement."
  }
  return "Lowered source obligation verified by Bayleaf against vue/ReactivityKernel."
}

const recordMember = async (
  ob: VueObligation,
  member: BayleafMemberOutcome | undefined,
  proved: ReceiptClaim[],
  findings: ReceiptFinding[],
  opts: VueComposeOptions
): Promise<void> => {
  const cycle = await decideReactiveObligation(ob, ob.ruleId, opts)
  const status = cycle?.status ?? (member?.outcome === "Correct" ? "proved" : member?.outcome === "Errors" ? "refuted" : "unknown")
  const level = cycle?.level ?? (status === "unknown" ? "unverified" : "smt-proved")
  if (status === "proved") {
    proved.push({
      ruleId: ob.ruleId,
      subject: ob.ruleId,
      property: `${ob.file}:${ob.line} ${ob.subject}`,
      level,
      detail: cycle?.detail ?? bindingDetail(ob),
    })
  } else {
    const ce = cycle?.counterexample ?? (status === "refuted" ? cleanCounterexample(ob, member) : undefined)
    const message = cycle?.detail ?? (status === "unknown" ? `No verified model for "${ob.subject}" at this site.` : ob.message)
    findings.push({
      severity: status === "unknown" ? "inconclusive" : "error",
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(message, ce),
      level,
      ...optCounterexample(ce),
    })
  }
}

/** Verify all extracted Vue 3 reactivity obligations in ONE batched Bayleaf kernel call. */
export const verifyVueObligationsWithBayleaf = async (obligations: readonly VueObligation[], opts: VueComposeOptions = {}): Promise<VueKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "VueProjectObligations"
  const source = buildVueBatchModule(userModuleName, obligations)
  const result =
    !opts.skipSmt && obligations.some((ob, i) => buildMember(ob, i) !== undefined)
      ? await runFrameworkKernel("vue/ReactivityKernel", userModuleName, source, "vue/reactive-destructure-loss", opts)
      : undefined
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  for (const [i, ob] of obligations.entries()) await recordMember(ob, findBayleafMember(result?.members ?? [], lemmaNameFor(ob, i), userModuleName), proved, findings, opts)
  return { ...(result !== undefined ? { result } : {}), findings, proved, coveredRuleIds }
}
