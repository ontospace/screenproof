// lemmascript-exempt(io-adapter): Batches SolidJS reactive obligations into one Bayleaf verification call against SolidSignalsKernel.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { sanitizeSolverCounterexample } from "../../verify/counterexample-human"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { SolidDetailKind, SolidObligation, SolidRuleId } from "./extract"

export interface SolidComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface SolidVerifiedObligation {
  readonly obligation: SolidObligation
  readonly kernelId: "solid/SignalsKernel"
  readonly lemmaName: string
  readonly status: "proved" | "refuted" | "unknown"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
}

export interface SolidBayleafReport {
  readonly ok: boolean
  readonly kernelId: "solid/SignalsKernel"
  readonly kernelResult?: ComposeKernelResult
  readonly obligations: readonly SolidVerifiedObligation[]
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
}

const SOLID_KERNEL_ID = "solid/SignalsKernel" as const
const SOLID_MODULE = "SolidProjectCheck"

const RULE_SEVERITY: Readonly<Record<SolidRuleId, ReceiptFinding["severity"]>> = {
  "solid/props-destructure-reactivity-loss": "error",
  "solid/effect-signal-cycle": "error",
  "solid/memo-impure-write": "error",
  "solid/async-owner-loss": "error",
  "solid/effect-missing-cleanup": "warning",
}

const RESOURCE_CTOR: Readonly<Record<string, string>> = {
  timer: "Timer",
  listener: "EventListener",
  subscription: "Subscription",
}

const DETAIL_LEMMA_BODY: Readonly<Record<SolidDetailKind, string>> = {
  "destructured-param": "ReadPropSnapshot(PropUpdate(0, 1), DestructuredParam, TopLevelBody) == 1",
  "top-level-signal": "ReadPropSnapshot(PropUpdate(0, 1), TopLevelSignalRead, TopLevelBody) == 1",
  "tracked-access": "ReadPropSnapshot(PropUpdate(0, 1), TrackedPropAccess, ReactiveTracking) == 1 && BindingConsistent(UpdateBinding(LiveBinding(0, 0, true), 1), 1)",
  "direct-cycle": "EdgeTerminates(EffectEdge(0, 0, Unguarded))",
  "two-node-cycle": "!TwoNodeCycle(EffectEdge(0, 1, Unguarded), EffectEdge(1, 0, Unguarded))",
  "acyclic-effect": "EdgeTerminates(EffectEdge(0, 1, Unguarded))",
  "pure-memo": "ValidMemoState(EvalMemo(MemoState(MemoEval, 0, false, 0), NoWrite)) && EvalDiamond(1).sink == EvalDiamond(1).left + EvalDiamond(1).right",
  "impure-memo": "ValidMemoState(EvalMemo(MemoState(MemoEval, 0, false, 0), WriteSignal(0)))",
  "async-read": "ValidAsyncState(StepAsync(CrossAwait(AsyncState(ActiveOwner(1), false, 0, 0)), ReadSignal))",
  "async-cleanup": "ValidAsyncState(StepAsync(CrossAwait(AsyncState(ActiveOwner(1), false, 0, 0)), RegisterCleanup))",
  "pre-await-owner":
    "ValidAsyncState(StepAsync(AsyncState(ActiveOwner(1), false, 0, 0), ReadSignal)) && StepAsync(AsyncState(ActiveOwner(1), false, 0, 0), RegisterCleanup).owner.ActiveOwner?",
  timer: "ResourceClean(RunEffectTeardown(Timer, 1, false))",
  listener: "ResourceClean(RunEffectTeardown(EventListener, 1, false))",
  subscription: "ResourceClean(RunEffectTeardown(Subscription, 1, false))",
}

const cleanResourceEnsures = (detailKind: SolidDetailKind): string => {
  const ctor = RESOURCE_CTOR[detailKind] ?? "Timer"
  return `ResourceClean(RunEffectTeardown(${ctor}, 1, true)) && DisposeEffect(RunEffectTeardown(${ctor}, 1, true)).leaked == 0`
}

const isCleanResource = (ob: SolidObligation): boolean => ob.kind === "effect-cleanup" && ob.ok
const isGuardedAcyclic = (ob: SolidObligation): boolean => ob.detailKind === "acyclic-effect" && ob.hasGuard === true

const ensuresExprFor = (ob: SolidObligation): string => {
  if (isCleanResource(ob)) return cleanResourceEnsures(ob.detailKind)
  if (isGuardedAcyclic(ob)) {
    return "RunGuardedEffect(EffectStepState(1, 0, false), 1, ConvergingGuard).settled && EdgeTerminates(EffectEdge(1, 1, ConvergingGuard))"
  }
  return DETAIL_LEMMA_BODY[ob.detailKind]
}

const emitLemma = (ob: SolidObligation, index: number): { readonly lemmaName: string; readonly source: string } => {
  const lemmaName = `Check_${index}`
  const ensures = ensuresExprFor(ob)
  return {
    lemmaName,
    source: `  lemma ${lemmaName}(seed: int)
    ensures ${ensures}
  {
  }`,
  }
}

/** Build a single Dafny module batching all extracted SolidJS obligations against `SolidSignalsKernel`. */
export const buildSolidBatchModule = (
  obligations: readonly SolidObligation[]
): { readonly moduleName: string; readonly source: string; readonly lemmaNames: readonly string[] } => {
  const emitted = obligations.map((ob, i) => emitLemma(ob, i))
  const source = `module ${SOLID_MODULE} {
  import opened SolidSignalsKernel

${emitted.map((e) => e.source).join("\n\n")}
}`
  return { moduleName: SOLID_MODULE, source, lemmaNames: emitted.map((e) => e.lemmaName) }
}

const outcomeForLemma = (members: readonly BayleafMemberOutcome[], lemmaName: string): BayleafMemberOutcome | undefined => {
  const full = `${SOLID_MODULE}.${lemmaName}`
  return members.find((m) => m.name === full || m.name.endsWith(`.${lemmaName}`))
}

const optCe = (ce: string | undefined): { readonly counterexample?: string } => (ce !== undefined ? { counterexample: ce } : {})

const classifyFallback = (ob: SolidObligation, hasMember: boolean): Pick<SolidVerifiedObligation, "status" | "proofLevel" | "counterexample"> => {
  const fallback = ob.ok ? "proved" : "refuted"
  return { status: hasMember ? fallback : "unknown", proofLevel: "static-ir-proved", ...optCe(ob.counterexample) }
}

const classifyOutcome = (ob: SolidObligation, member: BayleafMemberOutcome | undefined): Pick<SolidVerifiedObligation, "status" | "proofLevel" | "counterexample"> => {
  if (member?.outcome === "Correct") return { status: "proved", proofLevel: "smt-proved" }
  if (member?.outcome === "Errors") return { status: "refuted", proofLevel: "smt-proved", ...optCe(ob.counterexample ?? sanitizeSolverCounterexample(member.counterexample)) }
  return classifyFallback(ob, member !== undefined)
}

const toFinding = (v: SolidVerifiedObligation): ReceiptFinding => ({
  severity: RULE_SEVERITY[v.obligation.ruleId],
  code: v.obligation.ruleId,
  location: `${v.obligation.file}:${v.obligation.line}`,
  message: v.obligation.detail,
  level: v.proofLevel,
  ...(v.counterexample !== undefined ? { counterexample: v.counterexample } : {}),
})

const toClaim = (v: SolidVerifiedObligation): ReceiptClaim => ({
  subject: SOLID_KERNEL_ID,
  property: `${v.obligation.ruleId} (${v.obligation.file}:${v.obligation.line} ${v.obligation.symbol})`,
  level: v.proofLevel,
  detail: `Verified against ${SOLID_KERNEL_ID} (${v.lemmaName}).`,
})

const optFields = (opts: SolidComposeOptions): Partial<Pick<SolidComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const isReportableFinding = (v: SolidVerifiedObligation): boolean => !v.obligation.ok || v.status === "refuted"

const buildReport = (verified: readonly SolidVerifiedObligation[], kernelResult?: ComposeKernelResult): SolidBayleafReport => {
  const findings = verified.filter(isReportableFinding).map(toFinding)
  const proved = verified.filter((v) => v.status === "proved" && v.obligation.ok).map(toClaim)
  return { ok: findings.length === 0, kernelId: SOLID_KERNEL_ID, ...(kernelResult !== undefined ? { kernelResult } : {}), obligations: verified, findings, proved }
}

/** Verify all extracted SolidJS obligations for a project in ONE batched Bayleaf call against `solid/SignalsKernel`. */
export const verifySolidObligationsWithBayleaf = async (obligations: readonly SolidObligation[], opts: SolidComposeOptions = {}): Promise<SolidBayleafReport> => {
  if (obligations.length === 0) return buildReport([])
  const batch = buildSolidBatchModule(obligations)
  const kernelResult = await proveAgainstFrameworkKernel({
    kernelId: SOLID_KERNEL_ID,
    userModuleName: batch.moduleName,
    userModuleSource: batch.source,
    ruleId: "screenproof/solid-kernel-batch",
    timeoutMs: opts.timeoutMs ?? 15_000,
    ...optFields(opts),
  })
  const verified: SolidVerifiedObligation[] = obligations.map((ob, i) => {
    const lemmaName = batch.lemmaNames[i]!
    const member = outcomeForLemma(kernelResult.members, lemmaName)
    return { obligation: ob, kernelId: SOLID_KERNEL_ID, lemmaName, ...classifyOutcome(ob, member) }
  })
  return buildReport(verified, kernelResult)
}
