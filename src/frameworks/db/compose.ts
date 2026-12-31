// lemmascript-exempt(io-adapter): Batches extracted database & workflow obligations into one Bayleaf call against db/TransactionKernel.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { sanitizeSolverCounterexample } from "../../verify/counterexample-human"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { DbObligation, DbRuleId } from "./extract"

export interface DbComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface DbKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}

const RULE_TAGS: Readonly<Record<DbRuleId, string>> = {
  "db/transaction-leak": "TxLifecycle",
  "db/toctou-double-spend": "ToctouSpend",
  "db/webhook-non-idempotent": "WebhookIdem",
  "db/lock-unreleased": "LockRelease",
}

const lemmaNameFor = (ob: DbObligation, idx: number): string => `Obl_${idx}_${RULE_TAGS[ob.ruleId]}`

const buildTxLifecycleLemma = (name: string, ob: DbObligation): string => {
  if (ob.safe) {
    return `  lemma ${name}()\n    ensures IsTxExitSafe(true, false)\n  { SafeTxLifecycleHolds(); }`
  }
  return ob.queryAfterEnd === true ? `  lemma ${name}()\n    ensures IsTxExitSafe(true, true)\n  {}` : `  lemma ${name}()\n    ensures IsTxExitSafe(false, false)\n  {}`
}

const buildToctouLemma = (name: string, ob: DbObligation): string => {
  const mode = ob.guardMode ?? (ob.safe ? "AtomicConditional" : "Unguarded")
  return ob.safe
    ? `  lemma ${name}(b0: int, a: int, b: int)\n    requires b0 >= 0 && a > 0 && b > 0\n    ensures ApplyTwoRequests(b0, a, b, ${mode}) >= 0\n  { AtomicGuardPreventsDoubleSpend(b0, a, b, ${mode}); }`
    : `  lemma ${name}(b0: int, a: int, b: int)\n    requires b0 >= 0 && a > 0 && b > 0\n    ensures ApplyTwoRequests(b0, a, b, Unguarded) >= 0\n  {}`
}

const buildWebhookLemma = (name: string, ob: DbObligation): string =>
  ob.safe
    ? `  lemma ${name}(eventId: string)\n    ensures WebhookIdempotency(eventId, true)\n  { IdempotentRedeliveryHolds(eventId); }`
    : `  lemma ${name}(eventId: string)\n    ensures WebhookIdempotency(eventId, false)\n  {}`

const buildLockLemma = (name: string, ob: DbObligation): string => {
  const normalOnly = ob.releaseOnNormalOnly === true
  return ob.safe
    ? `  lemma ${name}()\n    ensures DistributedLockReleased(true, true)\n  { FinallyReleasesLockOnAllPaths(true); }`
    : `  lemma ${name}()\n    ensures DistributedLockReleased(false, ${normalOnly})\n  {}`
}

const BUILDERS: Readonly<Record<DbRuleId, (name: string, ob: DbObligation) => string>> = {
  "db/transaction-leak": buildTxLifecycleLemma,
  "db/toctou-double-spend": buildToctouLemma,
  "db/webhook-non-idempotent": buildWebhookLemma,
  "db/lock-unreleased": buildLockLemma,
}

/** Build a single batched Dafny module checking all DB obligations against `DbTransactionKernel`. */
export const buildDbBatchModule = (moduleName: string, obligations: readonly DbObligation[]): string => {
  const body = obligations.map((ob, idx) => BUILDERS[ob.ruleId](lemmaNameFor(ob, idx), ob)).join("\n\n")
  return `module ${moduleName} {\n  import opened DbTransactionKernel\n\n${body}\n}\n`
}

const findMember = (members: readonly BayleafMemberOutcome[], lemmaName: string): BayleafMemberOutcome | undefined =>
  members.find((m) => m.name === lemmaName || m.name.endsWith(`.${lemmaName}`))

const cleanCounterexample = (ob: DbObligation, member: BayleafMemberOutcome | undefined): string | undefined =>
  ob.counterexample ?? sanitizeSolverCounterexample(member?.counterexample)

const formatFailureMessage = (ob: DbObligation, member: BayleafMemberOutcome | undefined): string => {
  const ce = cleanCounterexample(ob, member)
  return ce === undefined ? ob.message : `${ob.message} Counterexample: ${ce}`
}

const pushSafeOutcome = (ob: DbObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level: "smt-proved", detail: "Verified against db/TransactionKernel." })
    return
  }
  if (member?.outcome === "Errors") {
    findings.push({ severity: "error", code: ob.ruleId, location: `${ob.file}:${ob.line}`, message: formatFailureMessage(ob, member), level: "smt-proved" })
  }
}

const pushBugOutcome = (ob: DbObligation, member: BayleafMemberOutcome | undefined, findings: ReceiptFinding[]): void => {
  const level: ProofLevel = member?.outcome === "Errors" ? "smt-proved" : "static-ir-proved"
  const ce = cleanCounterexample(ob, member)
  findings.push({
    severity: "error",
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: formatFailureMessage(ob, member),
    level,
    ...(ce !== undefined ? { counterexample: ce } : {}),
  })
}

const optFields = (opts: DbComposeOptions): Partial<Pick<DbComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const recordMember = (ob: DbObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (ob.safe) pushSafeOutcome(ob, member, proved, findings)
  else pushBugOutcome(ob, member, findings)
}

/** Verify all extracted database & workflow obligations in ONE batched Bayleaf kernel call. */
export const verifyDbObligationsWithBayleaf = async (obligations: readonly DbObligation[], opts: DbComposeOptions = {}): Promise<DbKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "DbProjectObligations"
  const result = await proveAgainstFrameworkKernel({
    kernelId: "db/TransactionKernel",
    userModuleName,
    userModuleSource: buildDbBatchModule(userModuleName, obligations),
    ruleId: "db/transaction-kernel",
    timeoutMs: opts.timeoutMs ?? 10_000,
    ...optFields(opts),
  })
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findMember(result.members, lemmaNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
