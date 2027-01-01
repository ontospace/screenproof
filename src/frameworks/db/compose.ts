// Run resource paths through the verified DB kernel and run relational
// transaction/delivery schedules through Z3. Evidence is scoped to each rule.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { findBayleafMember, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { DbObligation, DbRuleId } from "./extract"
import { buildResourceMethod, recordResourceResult } from "./resource-compose"
import { buildToctouSmt2, verifyToctouWithZ3 } from "./toctou-smt"
import { verifyWebhook } from "./webhook-verify"

export { buildToctouSmt2 }

export type DbComposeOptions = FrameworkComposeOptions

export interface DbKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}

const methodNameFor = (idx: number): string => `VerifyResource_${idx}`

export const buildDbBatchModule = (moduleName: string, obligations: readonly DbObligation[]): string => {
  const body = obligations
    .flatMap((ob, i) => {
      const code = buildResourceMethod(methodNameFor(i), ob)
      return code === undefined ? [] : [code]
    })
    .join("\n\n")
  return `module ${moduleName} {\n  import opened DbTransactionKernel\n\n${body}\n}\n`
}

const runResources = async (
  ruleId: DbRuleId,
  obligations: readonly DbObligation[],
  opts: DbComposeOptions,
  proved: ReceiptClaim[],
  findings: ReceiptFinding[]
): Promise<ComposeKernelResult | undefined> => {
  const hasMethods = obligations.some((ob) => buildResourceMethod("Probe", ob) !== undefined)
  const moduleName = "DbResourceObligations"
  const result = hasMethods ? await runFrameworkKernel("db/TransactionKernel", moduleName, buildDbBatchModule(moduleName, obligations), ruleId, opts) : undefined
  for (let i = 0; i < obligations.length; i += 1) {
    const ob = obligations[i]!
    const member = result !== undefined ? findBayleafMember(result.members, methodNameFor(i), moduleName) : undefined
    await recordResourceResult(ob, member, opts, proved, findings)
  }
  return result
}

export const verifyDbObligationsWithBayleaf = async (obligations: readonly DbObligation[], opts: DbComposeOptions = {}): Promise<DbKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const [tx, locks] = await Promise.all([
    runResources(
      "db/transaction-leak",
      obligations.filter((ob) => ob.ruleId === "db/transaction-leak"),
      opts,
      proved,
      findings
    ),
    runResources(
      "db/lock-unreleased",
      obligations.filter((ob) => ob.ruleId === "db/lock-unreleased"),
      opts,
      proved,
      findings
    ),
    ...obligations.flatMap((ob) =>
      ob.ruleId === "db/toctou-double-spend"
        ? [verifyToctouWithZ3(ob, opts, proved, findings)]
        : ob.ruleId === "db/webhook-non-idempotent"
          ? [verifyWebhook(ob, opts, proved, findings)]
          : []
    ),
  ])
  const result = tx ?? locks
  return { ...(result !== undefined ? { result } : {}), findings, proved, coveredRuleIds }
}
