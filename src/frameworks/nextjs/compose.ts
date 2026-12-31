// lemmascript-exempt(io-adapter): Batches Next.js Server obligations into one Bayleaf verification call against nextjs/ServerKernel.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { sanitizeSolverCounterexample } from "../../verify/counterexample-human"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { NextjsObligation, NextjsRuleId } from "./extract"

export interface NextjsComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface NextjsKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}

const RULE_TAGS: Readonly<Record<NextjsRuleId, string>> = {
  "nextjs/server-action-auth": "ActionAuth",
  "nextjs/cache-tenant-isolation": "CacheTenant",
  "nextjs/redirect-swallowed": "RedirectFlow",
  "nextjs/route-handler-auth": "RouteAuth",
}

const RULE_SEVERITY: Readonly<Record<NextjsRuleId, ReceiptFinding["severity"]>> = {
  "nextjs/server-action-auth": "error",
  "nextjs/cache-tenant-isolation": "error",
  "nextjs/redirect-swallowed": "error",
  "nextjs/route-handler-auth": "warning",
}

const lemmaNameFor = (ob: NextjsObligation, idx: number): string => `Obl_${idx}_${RULE_TAGS[ob.ruleId]}`

const buildActionAuthLemma = (name: string, ob: NextjsObligation): string =>
  ob.safe
    ? `  lemma ${name}()
    ensures ServerActionAuthDominatesMutation(StepAction(StepAction(InitActionState(), AuthCheck), DbWrite))
  { AuthBeforeWritePreservesDominance(InitActionState()); }`
    : `  lemma ${name}()
    ensures ServerActionAuthDominatesMutation(StepAction(InitActionState(), DbWrite))
  {}`

const buildCacheTenantLemma = (name: string, ob: NextjsObligation): string =>
  ob.safe
    ? `  lemma ${name}(t1: int, t2: int)
    ensures CacheKeyIsolatesTenant(TenantScoped(t2), CacheKey(true, t2))
    ensures !CanLeakAcrossTenants(TenantScoped(t2), CacheKey(true, t2), t1, t2)
  { ScopedKeyPreventsTenantLeak(t1, t2); }`
    : `  lemma ${name}(t1: int, t2: int)
    requires t1 != t2
    ensures CacheKeyIsolatesTenant(TenantScoped(t2), CacheKey(false, t1))
    ensures !CanLeakAcrossTenants(TenantScoped(t2), CacheKey(false, t1), t1, t2)
  {}`

const buildRouteAuthLemma = (name: string, ob: NextjsObligation): string =>
  ob.safe
    ? `  lemma ${name}(viaMiddleware: bool)
    ensures HandlerAuthIndependentOfMiddleware(EffectiveAuth(RouteRequest(viaMiddleware, true)), true)
  { InHandlerAuthSatisfiesMutation(viaMiddleware); }`
    : `  lemma ${name}()
    ensures HandlerAuthIndependentOfMiddleware(EffectiveAuth(RouteRequest(true, false)), true)
  {}`

const buildSafeRedirectLemma = (name: string, sig: string, catchMode: NextjsObligation["catchMode"]): string => {
  const disp = catchMode === "RethrowsSignal" ? "RethrowsSignal" : "OutsideTry"
  const helper = disp === "RethrowsSignal" ? "RethrowDeliversSignal" : "OutsideTryDeliversSignal"
  return `  lemma ${name}()
    ensures ControlFlowNotSwallowed(${disp})
    ensures DeliverSignal(${sig}, ${disp})
  { ${helper}(${sig}); }`
}

const buildRedirectLemma = (name: string, ob: NextjsObligation): string => {
  const sig = ob.signalKind ?? "RedirectSignal"
  if (ob.safe) return buildSafeRedirectLemma(name, sig, ob.catchMode)
  return `  lemma ${name}()
    ensures ControlFlowNotSwallowed(SwallowsSignal)
    ensures DeliverSignal(${sig}, SwallowsSignal)
  {}`
}

const BUILDERS: Readonly<Record<NextjsRuleId, (name: string, ob: NextjsObligation) => string>> = {
  "nextjs/server-action-auth": buildActionAuthLemma,
  "nextjs/cache-tenant-isolation": buildCacheTenantLemma,
  "nextjs/redirect-swallowed": buildRedirectLemma,
  "nextjs/route-handler-auth": buildRouteAuthLemma,
}

/** Build a single batched Dafny module checking all Next.js obligations against `NextjsServerKernel`. */
export const buildNextjsBatchModule = (moduleName: string, obligations: readonly NextjsObligation[]): string => {
  const body = obligations.map((ob, idx) => BUILDERS[ob.ruleId](lemmaNameFor(ob, idx), ob)).join("\n\n")
  return `module ${moduleName} {\n  import opened NextjsServerKernel\n\n${body}\n}\n`
}

const findMember = (members: readonly BayleafMemberOutcome[], lemmaName: string): BayleafMemberOutcome | undefined =>
  members.find((m) => m.name === lemmaName || m.name.endsWith(`.${lemmaName}`))

const pickCleanCounterexample = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined): string | undefined =>
  ob.counterexample ?? sanitizeSolverCounterexample(member?.counterexample)

const formatFailureMessage = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined): string => {
  const ce = pickCleanCounterexample(ob, member)
  return ce === undefined ? ob.message : `${ob.message} Counterexample: ${ce}`
}

const pushSafeOutcome = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level: "smt-proved", detail: "Verified against nextjs/ServerKernel." })
    return
  }
  if (member?.outcome === "Errors") {
    findings.push({
      severity: RULE_SEVERITY[ob.ruleId],
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(ob, member),
      level: "smt-proved",
    })
  }
}

const pushBugOutcome = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined, findings: ReceiptFinding[]): void => {
  const level: ProofLevel = member?.outcome === "Errors" ? "smt-proved" : "static-ir-proved"
  const ce = pickCleanCounterexample(ob, member)
  findings.push({
    severity: RULE_SEVERITY[ob.ruleId],
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: formatFailureMessage(ob, member),
    level,
    ...(ce !== undefined ? { counterexample: ce } : {}),
  })
}

const optFields = (opts: NextjsComposeOptions): Partial<Pick<NextjsComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const recordMember = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (ob.safe) pushSafeOutcome(ob, member, proved, findings)
  else pushBugOutcome(ob, member, findings)
}

/** Verify all extracted Next.js Server obligations in ONE batched Bayleaf kernel call. */
export const verifyNextjsObligationsWithBayleaf = async (obligations: readonly NextjsObligation[], opts: NextjsComposeOptions = {}): Promise<NextjsKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "NextjsProjectObligations"
  const result = await proveAgainstFrameworkKernel({
    kernelId: "nextjs/ServerKernel",
    userModuleName,
    userModuleSource: buildNextjsBatchModule(userModuleName, obligations),
    ruleId: "nextjs/server-kernel",
    timeoutMs: opts.timeoutMs ?? 12_000,
    ...optFields(opts),
  })
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findMember(result.members, lemmaNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
