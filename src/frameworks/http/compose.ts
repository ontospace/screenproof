// lemmascript-exempt(io-adapter): Batches HTTP server obligations into one Bayleaf verification call against http/MiddlewareAuthKernel.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { sanitizeSolverCounterexample } from "../../verify/counterexample-human"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { HttpAstObligation, HttpVerb } from "./extract"
import type { HttpGuardObligation } from "./guards"

export type HttpObligation = HttpAstObligation | HttpGuardObligation

export interface HttpComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface HttpKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}

const RULE_TAGS: Readonly<Record<HttpObligation["ruleId"], string>> = {
  "http/double-response": "DoubleResp",
  "http/unauthenticated-mutation": "AuthMut",
  "http/ssrf-url-bypass": "SsrfGuard",
  "http/path-traversal-bypass": "PathGuard",
  "http/error-middleware-order": "ErrOrder",
}

const PUBLIC_RULES = new Set<string>(["http/double-response", "http/unauthenticated-mutation", "http/ssrf-url-bypass", "http/path-traversal-bypass"])

const lemmaNameFor = (ob: HttpObligation, idx: number): string => `Obl_${idx}_${RULE_TAGS[ob.ruleId]}`

const verbOf = (ob: HttpObligation): HttpVerb => ("method" in ob && ob.method !== undefined ? ob.method : "POST")

const buildDoubleRespLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}()
    ensures SingleResponseInvariant(EvalDoubleSend(true))
  { EarlyReturnPreventsDoubleSend(); }`
    : `  lemma ${name}()
    ensures SingleResponseInvariant(EvalDoubleSend(false))
  {}`

const buildAuthMutLemma = (name: string, ob: HttpObligation): string => {
  const v = verbOf(ob)
  return ob.safe
    ? `  lemma ${name}()
    ensures AuthDominatesMutation(${v}, true, StepRouteExec(InitRouteExec(${v}), ApplyAuthMiddleware).auth)
  { AuthMiddlewareProtectsMutation(${v}); }`
    : `  lemma ${name}()
    ensures AuthDominatesMutation(${v}, true, Unauthenticated)
  {}`
}

const buildGuardLemma = (name: string, safe: boolean): string =>
  safe
    ? `  lemma ${name}()
    ensures GuardBlocksBypass(StrictOriginOrPathGuard)
  { StrictGuardBlocksBypass(); }`
    : `  lemma ${name}()
    ensures GuardBlocksBypass(WeakStringGuard)
  {}`

const safeNum = (v: number | undefined, fallback: number): number => (v !== undefined ? v : fallback)
const buildErrorOrderLemma = (name: string, ob: HttpObligation): string => {
  const errIdx = "errOrder" in ob ? safeNum(ob.errOrder, 0) : 0
  const lastIdx = "lastRouteOrder" in ob ? safeNum(ob.lastRouteOrder, 1) : 1
  return `  lemma ${name}()
    ensures ErrorHandlerCoversAllRoutes(${errIdx}, ${lastIdx})
  {}`
}

const buildLemma = (ob: HttpObligation, idx: number): string => {
  const name = lemmaNameFor(ob, idx)
  if (ob.ruleId === "http/double-response") return buildDoubleRespLemma(name, ob.safe)
  if (ob.ruleId === "http/unauthenticated-mutation") return buildAuthMutLemma(name, ob)
  if (ob.ruleId === "http/error-middleware-order") return buildErrorOrderLemma(name, ob)
  return buildGuardLemma(name, ob.safe)
}

/** Build a single batched Dafny module checking all HTTP obligations against `HttpMiddlewareAuthKernel`. */
export const buildHttpBatchModule = (moduleName: string, obligations: readonly HttpObligation[]): string => {
  const body = obligations.map((ob, idx) => buildLemma(ob, idx)).join("\n\n")
  return `module ${moduleName} {\n  import opened HttpMiddlewareAuthKernel\n\n${body}\n}\n`
}

const findMember = (members: readonly BayleafMemberOutcome[], lemmaName: string): BayleafMemberOutcome | undefined =>
  members.find((m) => m.name === lemmaName || m.name.endsWith(`.${lemmaName}`))

const cleanCounterexample = (ob: HttpObligation, member: BayleafMemberOutcome | undefined): string | undefined =>
  sanitizeSolverCounterexample(ob.counterexample ?? member?.counterexample)

const formatFindingMessage = (ob: HttpObligation, ce: string | undefined): string => (ce === undefined ? ob.message : `${ob.message} Counterexample: ${ce}`)

const ceField = (ce: string | undefined): { readonly counterexample?: string } => (ce !== undefined ? { counterexample: ce } : {})

const pushSafe = (ob: HttpObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (!PUBLIC_RULES.has(ob.ruleId)) return
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level: "smt-proved", detail: "Verified against http/MiddlewareAuthKernel." })
    return
  }
  if (member?.outcome !== "Errors") return
  const ce = cleanCounterexample(ob, member)
  findings.push({ severity: "error", code: ob.ruleId, location: `${ob.file}:${ob.line}`, message: formatFindingMessage(ob, ce), level: "smt-proved", ...ceField(ce) })
}

const pushBug = (ob: HttpObligation, member: BayleafMemberOutcome | undefined, findings: ReceiptFinding[]): void => {
  if (!PUBLIC_RULES.has(ob.ruleId)) return
  const level: ProofLevel = member?.outcome === "Errors" ? "smt-proved" : "static-ir-proved"
  const ce = cleanCounterexample(ob, member)
  findings.push({
    severity: "error",
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: formatFindingMessage(ob, ce),
    level,
    ...(ce !== undefined ? { counterexample: ce } : {}),
  })
}

const recordMember = (ob: HttpObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (ob.safe) pushSafe(ob, member, proved, findings)
  else pushBug(ob, member, findings)
}

const optFields = (opts: HttpComposeOptions): Partial<Pick<HttpComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

/** Verify all extracted HTTP server obligations in ONE batched Bayleaf kernel call. */
export const verifyHttpObligationsWithBayleaf = async (obligations: readonly HttpObligation[], opts: HttpComposeOptions = {}): Promise<HttpKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId).filter((r) => PUBLIC_RULES.has(r)))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "HttpProjectObligations"
  const result = await proveAgainstFrameworkKernel({
    kernelId: "http/MiddlewareAuthKernel",
    userModuleName,
    userModuleSource: buildHttpBatchModule(userModuleName, obligations),
    ruleId: "http/middleware-auth-kernel",
    timeoutMs: opts.timeoutMs ?? 10_000,
    ...optFields(opts),
  })
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findMember(result.members, lemmaNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
