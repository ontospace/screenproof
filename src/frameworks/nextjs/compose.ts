// Compose extracted Next.js source obligations with the corresponding server-kernel transitions.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { findBayleafMember, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import { emitAuthSourceMethod } from "../server-flow/auth-flow"
import { emitSourceCacheMethod } from "./cache-flow"
import type { NextjsObligation, NextjsRuleId } from "./extract"
import { emitNextSignalMethod } from "./signal-flow"

export type NextjsComposeOptions = FrameworkComposeOptions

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

const methodNameFor = (ob: NextjsObligation, idx: number): string => `Verify_${idx}_${RULE_TAGS[ob.ruleId]}`

const detailFor: Readonly<Record<NextjsRuleId, string>> = {
  "nextjs/server-action-auth": "Bayleaf checked guarded persistent writes under declared caller identity and storage contracts.",
  "nextjs/route-handler-auth": "Bayleaf checked guarded persistent writes under declared caller identity and storage contracts.",
  "nextjs/cache-tenant-isolation": "Bayleaf checked the relation between two invocations of the same cache site under the modeled key serialization and tenant string contracts.",
  "nextjs/redirect-swallowed": "Bayleaf checked guarded source completions against the Next.js exception identity kernel.",
}

const buildMember = (ob: NextjsObligation, index: number): string | undefined => {
  const name = methodNameFor(ob, index)
  if (ob.ruleId === "nextjs/cache-tenant-isolation") return ob.cacheModel === undefined ? undefined : emitSourceCacheMethod(name, ob.cacheModel)
  if (ob.ruleId === "nextjs/redirect-swallowed") return ob.signalFlow === undefined ? undefined : emitNextSignalMethod(name, ob.signalFlow)
  return ob.authFlow === undefined || ob.authFlow.status === "inconclusive" ? undefined : emitAuthSourceMethod(name, ob.authFlow.flow)
}

export const buildNextjsBatchModule = (moduleName: string, obligations: readonly NextjsObligation[]): string => {
  const body = obligations
    .flatMap((ob, i) => {
      const method = buildMember(ob, i)
      return method === undefined ? [] : [method]
    })
    .join("\n\n")
  return `module ${moduleName} {\n  import opened NextjsServerKernel\n\n${body}\n}\n`
}

const record = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined, reason: string | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  const location = `${ob.file}:${ob.line}`
  if (member?.outcome === "Errors" && ob.counterexample !== undefined) {
    findings.push({
      severity: ob.ruleId === "nextjs/route-handler-auth" ? "warning" : "error",
      code: ob.ruleId,
      location,
      message: ob.message,
      level: "smt-proved",
      counterexample: ob.counterexample,
    })
    return
  }
  if (member?.outcome === "Correct" && ob.incompleteReason === undefined && ob.counterexample === undefined) {
    proved.push({ subject: ob.subject, ruleId: ob.ruleId, file: ob.file, line: ob.line, property: ob.message, level: "smt-proved", detail: detailFor[ob.ruleId] })
    return
  }
  const detail =
    ob.incompleteReason ?? (member?.outcome === "Errors" ? "the solver result did not have a matching source replay" : reason) ?? "Bayleaf did not confirm the source model outcome"
  findings.push({ severity: "inconclusive", code: ob.ruleId, location, message: `${ob.message} Verification incomplete: ${detail}.` })
}

export const verifyNextjsObligationsWithBayleaf = async (obligations: readonly NextjsObligation[], opts: NextjsComposeOptions = {}): Promise<NextjsKernelBatchResult> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const module = "NextjsProjectObligations"
  const result = obligations.some((ob, index) => buildMember(ob, index) !== undefined)
    ? await runFrameworkKernel("nextjs/ServerKernel", module, buildNextjsBatchModule(module, obligations), "nextjs/server-kernel", opts)
    : undefined
  obligations.forEach((ob, index) => {
    const member = result === undefined ? undefined : findBayleafMember(result.members, methodNameFor(ob, index), module)
    record(ob, member, result?.reason, proved, findings)
    if (member?.outcome === "Correct" || member?.outcome === "Errors") coveredRuleIds.add(ob.ruleId)
  })
  return { ...(result === undefined ? {} : { result }), findings, proved, coveredRuleIds }
}
