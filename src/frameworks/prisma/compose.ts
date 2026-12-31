// lemmascript-exempt(io-adapter): Batches extracted Prisma obligations into one Bayleaf call against prisma/PrismaKernel.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafBackend, BayleafMemberOutcome } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { sanitizeSolverCounterexample } from "../../verify/counterexample-human"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { PrismaObligation, PrismaRuleId } from "./extract"

export interface PrismaComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface PrismaKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}

const RULE_TAGS: Readonly<Record<PrismaRuleId, string>> = {
  "prisma/tx-client-escape": "TxEscape",
  "prisma/tenant-scope-missing": "TenantScope",
  "prisma/find-then-create-race": "FindCreateRace",
  "prisma/sensitive-field-leak": "SensitiveLeak",
}

const RULE_SEVERITY: Readonly<Record<PrismaRuleId, "error" | "warning">> = {
  "prisma/tx-client-escape": "error",
  "prisma/tenant-scope-missing": "error",
  "prisma/find-then-create-race": "error",
  "prisma/sensitive-field-leak": "warning",
}

const lemmaNameFor = (ob: PrismaObligation, idx: number): string => `Obl_${idx}_${RULE_TAGS[ob.ruleId]}`

const buildTxEscapeLemma = (name: string, ob: PrismaObligation): string =>
  ob.safe ? `  lemma ${name}()\n    ensures IsTxClientCallSafe(false)\n  { TxClientIsolationHolds(); }` : `  lemma ${name}()\n    ensures IsTxClientCallSafe(true)\n  {}`

const buildTenantScopeLemma = (name: string, ob: PrismaObligation): string => {
  const mode = ob.tenantScopeMode ?? (ob.safe ? "TenantScopedField" : "UnscopedTenant")
  return ob.safe
    ? `  lemma ${name}()\n    ensures TenantScopeEnforced(1, 3, ${mode})\n  { ScopedMutationProtectsForeignTenants(1, 3, ${mode}); }`
    : `  lemma ${name}()\n    ensures TenantScopeEnforced(1, 3, UnscopedTenant)\n  {}`
}

const buildRaceLemma = (name: string, ob: PrismaObligation): string => {
  const mode = ob.createMode ?? (ob.safe ? "AtomicUpsert" : "UnguardedFindThenCreate")
  return ob.safe
    ? `  lemma ${name}()\n    ensures NoFindThenCreateRace(${mode})\n  { GuardedCreatePreventsDuplicates(${mode}); }`
    : `  lemma ${name}()\n    ensures NoFindThenCreateRace(UnguardedFindThenCreate)\n  {}`
}

const positiveOrOne = (n: number | undefined): number => (n !== undefined && n > 0 ? n : 1)
const defaultProjectionMode = (safe: boolean): string => (safe ? "SelectExcludesSensitive" : "FullModelReturn")

const buildSensitiveLemma = (name: string, ob: PrismaObligation): string => {
  const count = positiveOrOne(ob.sensitiveCount)
  const mode = ob.projectionMode ?? defaultProjectionMode(ob.safe)
  return ob.safe
    ? `  lemma ${name}()\n    ensures SensitiveFieldsExcluded(${count}, ${mode})\n  { ProjectionExcludesSensitiveFields(${count}, ${mode}); }`
    : `  lemma ${name}()\n    ensures SensitiveFieldsExcluded(${count}, FullModelReturn)\n  {}`
}

const BUILDERS: Readonly<Record<PrismaRuleId, (name: string, ob: PrismaObligation) => string>> = {
  "prisma/tx-client-escape": buildTxEscapeLemma,
  "prisma/tenant-scope-missing": buildTenantScopeLemma,
  "prisma/find-then-create-race": buildRaceLemma,
  "prisma/sensitive-field-leak": buildSensitiveLemma,
}

/** Build a single batched Dafny module checking all Prisma obligations against `PrismaKernel`. */
export const buildPrismaBatchModule = (moduleName: string, obligations: readonly PrismaObligation[]): string => {
  const body = obligations.map((ob, idx) => BUILDERS[ob.ruleId](lemmaNameFor(ob, idx), ob)).join("\n\n")
  return `module ${moduleName} {\n  import opened PrismaKernel\n\n${body}\n}\n`
}

const findMember = (members: readonly BayleafMemberOutcome[], lemmaName: string): BayleafMemberOutcome | undefined =>
  members.find((m) => m.name === lemmaName || m.name.endsWith(`.${lemmaName}`))

const cleanCounterexample = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined): string | undefined =>
  ob.counterexample ?? sanitizeSolverCounterexample(member?.counterexample)

const formatFailureMessage = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined): string => {
  const ce = cleanCounterexample(ob, member)
  return ce === undefined ? ob.message : `${ob.message} Counterexample: ${ce}`
}

const optCe = (ce: string | undefined): { readonly counterexample?: string } => (ce !== undefined ? { counterexample: ce } : {})

const pushFinding = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined, level: ProofLevel, findings: ReceiptFinding[]): void => {
  const ce = cleanCounterexample(ob, member)
  findings.push({
    severity: RULE_SEVERITY[ob.ruleId],
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: formatFailureMessage(ob, member),
    level,
    ...optCe(ce),
  })
}

const pushSafeOutcome = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level: "smt-proved", detail: "Verified against prisma/PrismaKernel." })
    return
  }
  if (member?.outcome === "Errors") pushFinding(ob, member, "smt-proved", findings)
}

const pushBugOutcome = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined, findings: ReceiptFinding[]): void => {
  const level: ProofLevel = member?.outcome === "Errors" ? "smt-proved" : "static-ir-proved"
  pushFinding(ob, member, level, findings)
}

const optFields = (opts: PrismaComposeOptions): Partial<Pick<PrismaComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const recordMember = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (ob.safe) pushSafeOutcome(ob, member, proved, findings)
  else pushBugOutcome(ob, member, findings)
}

/** Verify all extracted Prisma obligations in ONE batched Bayleaf kernel call. */
export const verifyPrismaObligationsWithBayleaf = async (obligations: readonly PrismaObligation[], opts: PrismaComposeOptions = {}): Promise<PrismaKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "PrismaProjectObligations"
  const result = await proveAgainstFrameworkKernel({
    kernelId: "prisma/PrismaKernel",
    userModuleName,
    userModuleSource: buildPrismaBatchModule(userModuleName, obligations),
    ruleId: "prisma/prisma-kernel",
    timeoutMs: opts.timeoutMs ?? 10_000,
    ...optFields(opts),
  })
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findMember(result.members, lemmaNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
