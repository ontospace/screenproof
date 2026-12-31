// lemmascript-exempt(io-adapter): Batched Bayleaf composer checking extracted Angular obligations in one proveAgainstFrameworkKernel call.
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { AngularObligation, AngularObligationKind } from "./extract"

export interface AngularComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface AngularVerifiedObligation {
  readonly obligation: AngularObligation
  readonly memberName: string
  readonly verified: boolean
  readonly outcome: "proved" | "refuted" | "unverified"
  readonly proofLevel: "smt-proved" | "static-ir-proved"
}

export interface AngularBatchComposeResult {
  readonly kernelResult?: ComposeKernelResult
  readonly verified: readonly AngularVerifiedObligation[]
}

const SUB_STRATEGIES: Readonly<Record<string, string>> = {
  takeUntilDestroyed: "TakeUntilDestroyed",
  takeUntil: "TakeUntilDestroySubject",
  destroyRef: "DestroyRefOnDestroy",
  ngOnDestroy: "NgOnDestroyUnsubscribe",
}

const subStrategyToDafny = (strategy: string | undefined): string => (strategy !== undefined ? (SUB_STRATEGIES[strategy] ?? "NoCleanup") : "NoCleanup")

const subLemma = (name: string, ob: AngularObligation): string => {
  const strat = subStrategyToDafny(ob.strategy)
  return ob.safe
    ? `  lemma ${name}(events: seq<SubEvent>)
    ensures RunSubTrace(InitSubState(${strat}), events).leakedAfterDestroy == 0
  {
    SubTracePreservesNoLeak(InitSubState(${strat}), events);
  }`
    : `  lemma ${name}()
    ensures DestroyComponent(SubState(true, 1, 0, NoCleanup)).leakedAfterDestroy == 0
  {
  }`
}

const computedLemma = (name: string, ob: AngularObligation): string =>
  ob.safe
    ? `  lemma ${name}(sigId: int)
    ensures ComputedPure(StepComputed(InitComputed(), SigRead(sigId)))
  {
    PureReadPreservesComputed(InitComputed(), sigId);
  }`
    : `  lemma ${name}(sigId: int)
    ensures ComputedPure(StepComputed(InitComputed(), SigSet(sigId)))
  {
  }`

const effectLemma = (name: string, ob: AngularObligation): string =>
  ob.safe
    ? `  lemma ${name}(sigId: int)
    ensures EvaluateEffect(EffectSpec(sigId, sigId, true, true, 1)) != EffectCycles
  {
    AcyclicEffectNeverCycles(EffectSpec(sigId, sigId, true, true, 1));
  }`
    : `  lemma ${name}(sigId: int)
    ensures EvaluateEffect(EffectSpec(sigId, sigId, false, false, 0)) != EffectCycles
  {
  }`

const onPushLemma = (name: string, ob: AngularObligation): string =>
  ob.safe
    ? `  lemma ${name}(slot: InputSlot)
    ensures var updated := ReplaceRef(slot, slot.refId + 1);
            RunChangeDetection(OnPushCD, slot.refId, updated).renderedVersion == updated.contentVersion
  {
    OnPushNewRefUpdatesView(slot, slot.refId + 1);
  }`
    : `  lemma ${name}(slot: InputSlot)
    requires slot.renderedVersion == slot.contentVersion
    ensures var mutated := MutateInPlace(slot);
            RunChangeDetection(OnPushCD, slot.refId, mutated).renderedVersion == mutated.contentVersion
  {
  }`

const flattenLemma = (name: string, ob: AngularObligation): string => {
  if (!ob.safe) {
    return `  lemma ${name}()
    ensures var s1 := StartFlattenReq(InitRaceState(MergeMap));
            var s2 := StartFlattenReq(s1);
            var s3 := CompleteFlattenReq(s2, 1);
            CompleteFlattenReq(s3, 0).staleOverwrites == 0
  {
  }`
  }
  const op = ob.strategy === "exhaustMap" ? "ExhaustMap" : "SwitchMap"
  const helper = op === "ExhaustMap" ? "ExhaustMapPreventsStaleOverwrite" : "SwitchMapPreventsStaleOverwrite"
  return `  lemma ${name}(s: RaceState, reqId: int)
    requires ValidRaceState(s) && s.op == ${op} && (reqId < s.committedReq || reqId != s.activeReq)
    ensures CompleteFlattenReq(s, reqId).staleOverwrites == s.staleOverwrites
  {
    ${helper}(s, reqId);
  }`
}

const LEMMA_BUILDERS: Readonly<Record<AngularObligationKind, (name: string, ob: AngularObligation) => string>> = {
  subscription: subLemma,
  computed: computedLemma,
  effect: effectLemma,
  onpush: onPushLemma,
  flatten: flattenLemma,
}

const memberNameFor = (idx: number, ob: AngularObligation): string => `Ob${idx}_${ob.kind}`

/** Build a single batched Dafny module checking all extracted Angular obligations against `AngularSignalsRxKernel`. */
export const buildAngularBatchModule = (moduleName: string, obligations: readonly AngularObligation[]): string => {
  const lemmas = obligations.map((ob, idx) => LEMMA_BUILDERS[ob.kind](memberNameFor(idx, ob), ob)).join("\n\n")
  return `module ${moduleName} {
  import opened AngularSignalsRxKernel

${lemmas}
}
`
}

const outcomeFromMember = (member: BayleafMemberOutcome | undefined): AngularVerifiedObligation["outcome"] => {
  if (member === undefined) return "unverified"
  if (member.outcome === "Correct") return "proved"
  return member.outcome === "Errors" ? "refuted" : "unverified"
}

const proofLevelFor = (outcome: AngularVerifiedObligation["outcome"]): AngularVerifiedObligation["proofLevel"] =>
  outcome === "proved" || outcome === "refuted" ? "smt-proved" : "static-ir-proved"

const optFields = (opts: AngularComposeOptions): Partial<Pick<AngularComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const mapMemberOutcomes = (moduleName: string, obligations: readonly AngularObligation[], res: ComposeKernelResult): readonly AngularVerifiedObligation[] => {
  const byName = new Map(res.members.map((m) => [m.name, m]))
  return obligations.map((ob, idx) => {
    const shortName = memberNameFor(idx, ob)
    const member = byName.get(`${moduleName}.${shortName}`) ?? byName.get(shortName)
    const outcome = outcomeFromMember(member)
    return {
      obligation: ob,
      memberName: `${moduleName}.${shortName}`,
      verified: outcome === "proved",
      outcome,
      proofLevel: proofLevelFor(outcome),
    }
  })
}

/** Verify all extracted Angular obligations for a project in ONE batched `proveAgainstFrameworkKernel` call. */
export const verifyAngularBatchWithBayleaf = async (obligations: readonly AngularObligation[], opts: AngularComposeOptions = {}): Promise<AngularBatchComposeResult> => {
  if (obligations.length === 0) return { verified: [] }
  const moduleName = "AngularBatchCheck"
  const userModuleSource = buildAngularBatchModule(moduleName, obligations)
  const kernelResult = await proveAgainstFrameworkKernel({
    kernelId: "angular/SignalsRxKernel",
    userModuleName: moduleName,
    userModuleSource,
    ruleId: "angular/SignalsRxKernel",
    timeoutMs: opts.timeoutMs ?? 12_000,
    ...optFields(opts),
  })
  return { kernelResult, verified: mapMemberOutcomes(moduleName, obligations, kernelResult) }
}
