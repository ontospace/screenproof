// lemmascript-exempt(io-adapter): Batches Vue 3 reactivity obligations into one Bayleaf verification call against vue/ReactivityKernel.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { VueObligation, VueRuleId } from "./extract"

export interface VueComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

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

const buildDestructureLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}(v0: int, v1: int)
    ensures TracksUpdates(DestructureBinding(ReactiveProxy, true))
    ensures ReadObservedVersion(DestructureBinding(ReactiveProxy, true), v0, v1) == v1
  { ToRefsPreservesTracking(v0, v1); }`
    : `  lemma ${name}(v0: int, v1: int)
    ensures TracksUpdates(DestructureBinding(ReactiveProxy, false))
  {}`

const buildAsyncTrackLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}()
    ensures IsEffectPhaseTracked(SyncBeforeAwait)
  {}`
    : `  lemma ${name}()
    ensures IsEffectPhaseTracked(AfterAwait)
  {}`

const buildAsyncRaceLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}(prevCanceled: int, activeEpoch: int)
    requires prevCanceled <= activeEpoch
    ensures IsEpochCanceled(NextCanceledUpTo(true, prevCanceled, activeEpoch), activeEpoch)
  {}`
    : `  lemma ${name}(prevCanceled: int, activeEpoch: int)
    requires prevCanceled < activeEpoch
    ensures IsEpochCanceled(NextCanceledUpTo(false, prevCanceled, activeEpoch), activeEpoch)
  {}`

const buildCycleLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}(value: int, limit: int)
    requires value >= limit
    ensures WatchConverges(true, true) && StepMonotoneCycle(value, limit, true) == value
  { GuardedCycleStopsAtFixedPoint(value, limit); }`
    : `  lemma ${name}(value: int, limit: int)
    ensures WatchConverges(true, false) && StepMonotoneCycle(value, limit, false) == value
  {}`

const buildComputedLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}(writes: int)
    requires IsPureComputed(writes)
    ensures IsPureComputed(ApplyEvalStep(writes, PureRead))
  { PureReadPreservesPurity(writes); }`
    : `  lemma ${name}(writes: int)
    requires writes >= 0
    ensures IsPureComputed(ApplyEvalStep(writes, WriteReactive))
  {}`

const BUILDERS: Readonly<Record<VueRuleId, (name: string, safe: boolean) => string>> = {
  "vue/reactive-destructure-loss": buildDestructureLemma,
  "vue/watch-effect-async-tracking-loss": buildAsyncTrackLemma,
  "vue/watch-async-stale-race": buildAsyncRaceLemma,
  "vue/watch-cycle-divergence": buildCycleLemma,
  "vue/computed-impure-write": buildComputedLemma,
}

/** Build a single batched Dafny module checking all Vue obligations against `VueReactivityKernel`. */
export const buildVueBatchModule = (moduleName: string, obligations: readonly VueObligation[]): string => {
  const body = obligations.map((ob, idx) => BUILDERS[ob.ruleId](lemmaNameFor(ob, idx), ob.safe)).join("\n\n")
  return `module ${moduleName} {\n  import opened VueReactivityKernel\n\n${body}\n}\n`
}

const findMember = (members: readonly BayleafMemberOutcome[], lemmaName: string): BayleafMemberOutcome | undefined =>
  members.find((m) => m.name === lemmaName || m.name.endsWith(`.${lemmaName}`))

const formatFailureMessage = (ob: VueObligation, member: BayleafMemberOutcome | undefined): string => {
  const ce = ob.counterexample ?? member?.counterexample
  return ce === undefined ? ob.message : `${ob.message} Counterexample: ${ce}`
}

const pushSafeOutcome = (ob: VueObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level: "smt-proved", detail: "Verified against vue/ReactivityKernel." })
    return
  }
  if (member?.outcome === "Errors") {
    findings.push({ severity: "error", code: ob.ruleId, location: `${ob.file}:${ob.line}`, message: formatFailureMessage(ob, member), level: "smt-proved" })
  }
}

const pushBugOutcome = (ob: VueObligation, member: BayleafMemberOutcome | undefined, findings: ReceiptFinding[]): void => {
  const level: ProofLevel = member?.outcome === "Errors" ? "smt-proved" : "static-ir-proved"
  findings.push({ severity: "error", code: ob.ruleId, location: `${ob.file}:${ob.line}`, message: formatFailureMessage(ob, member), level })
}

const optFields = (opts: VueComposeOptions): Partial<Pick<VueComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const recordMember = (ob: VueObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (ob.safe) pushSafeOutcome(ob, member, proved, findings)
  else pushBugOutcome(ob, member, findings)
}

/** Verify all extracted Vue 3 reactivity obligations in ONE batched Bayleaf kernel call. */
export const verifyVueObligationsWithBayleaf = async (obligations: readonly VueObligation[], opts: VueComposeOptions = {}): Promise<VueKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "VueProjectObligations"
  const result = await proveAgainstFrameworkKernel({
    kernelId: "vue/ReactivityKernel",
    userModuleName,
    userModuleSource: buildVueBatchModule(userModuleName, obligations),
    ruleId: "vue/reactivity-kernel",
    timeoutMs: opts.timeoutMs ?? 10_000,
    ...optFields(opts),
  })
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findMember(result.members, lemmaNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
