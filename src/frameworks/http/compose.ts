// Compose response and identity events with the HTTP kernel. URL/path proofs retain their own
// checker evidence and never borrow a solver verdict from an unrelated kernel lemma.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { findBayleafMember, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import { emitAuthSourceMethod } from "../server-flow/auth-flow"
import type { HttpAstObligation } from "./extract"
import { emitDoubleResponseMethod } from "./extract-double-response"
import type { HttpGuardObligation } from "./guards"

export type HttpObligation = HttpAstObligation | HttpGuardObligation
export type HttpComposeOptions = FrameworkComposeOptions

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

const methodNameFor = (ob: HttpObligation, idx: number): string => `Verify_${idx}_${RULE_TAGS[ob.ruleId]}`

const looksGuard = (ob: HttpObligation): ob is HttpGuardObligation => ob.ruleId === "http/ssrf-url-bypass" || ob.ruleId === "http/path-traversal-bypass"

const buildMember = (ob: HttpObligation, index: number): string | undefined => {
  if (looksGuard(ob)) return undefined
  const name = methodNameFor(ob, index)
  if (ob.ruleId === "http/double-response" && ob.responseFlow !== undefined) return emitDoubleResponseMethod(name, ob.responseFlow)
  if (ob.ruleId === "http/unauthenticated-mutation" && ob.authFlow !== undefined && ob.authFlow.status !== "inconclusive") return emitAuthSourceMethod(name, ob.authFlow.flow)
  if (ob.ruleId === "http/error-middleware-order" && ob.errOrder !== undefined && ob.lastRouteOrder !== undefined) {
    return `  lemma ${name}()\n    ensures ErrorHandlerCoversAllRoutes(${ob.errOrder}, ${ob.lastRouteOrder})\n  {}`
  }
  return undefined
}

export const buildHttpBatchModule = (moduleName: string, obligations: readonly HttpObligation[]): string => {
  const body = obligations
    .flatMap((ob, i) => {
      const member = buildMember(ob, i)
      return member === undefined ? [] : [member]
    })
    .join("\n\n")
  return `module ${moduleName} {\n  import opened HttpMiddlewareAuthKernel\n\n${body}\n}\n`
}

const recordGuard = (ob: HttpGuardObligation, proved: ReceiptClaim[], findings: ReceiptFinding[]): boolean => {
  const location = `${ob.file}:${ob.line}`
  if (ob.safe && !ob.inconclusive && ob.defensiveEvidence !== undefined) {
    proved.push({ subject: ob.symbol, ruleId: ob.ruleId, file: ob.file, line: ob.line, property: ob.message, level: "static-ir-proved", detail: ob.defensiveEvidence })
    return true
  }
  if (!ob.safe && !ob.inconclusive && ob.proofLevel === "smt-proved" && ob.counterexample !== undefined) {
    findings.push({ severity: "error", code: ob.ruleId, location, message: ob.message, level: "smt-proved", counterexample: ob.counterexample })
    return true
  }
  const message = ob.inconclusive
    ? ob.message
    : ob.safe
      ? `The available string model cannot establish the full defensive policy for "${ob.symbol}".`
      : `A complete guard result is unavailable for "${ob.symbol}".`
  findings.push({ severity: "inconclusive", code: ob.ruleId, location, message })
  return false
}

const recordSource = (ob: HttpAstObligation, member: BayleafMemberOutcome | undefined, reason: string | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): boolean => {
  if (ob.ruleId === "http/error-middleware-order") return false
  const location = `${ob.file}:${ob.line}`
  if (member?.outcome === "Errors" && ob.counterexample !== undefined) {
    findings.push({ severity: "error", code: ob.ruleId, location, message: ob.message, level: "smt-proved", counterexample: ob.counterexample })
    return true
  }
  if (member?.outcome === "Correct" && ob.incompleteReason === undefined && ob.counterexample === undefined) {
    const detail =
      ob.ruleId === "http/unauthenticated-mutation"
        ? "Bayleaf checked guarded writes under declared caller identity and storage contracts."
        : ob.responseDialect === "hono"
          ? "Bayleaf checked the response returned at the Hono handler boundary."
          : "Bayleaf checked guarded response attempts against the HTTP response kernel."
    proved.push({ subject: ob.symbol, ruleId: ob.ruleId, file: ob.file, line: ob.line, property: ob.message, level: "smt-proved", detail })
    return true
  }
  const detail =
    ob.incompleteReason ?? (member?.outcome === "Errors" ? "the solver result did not have a matching source replay" : reason) ?? "Bayleaf did not confirm the source model outcome"
  findings.push({ severity: "inconclusive", code: ob.ruleId, location, message: `${ob.message} Verification incomplete: ${detail}.` })
  return false
}

export const verifyHttpObligationsWithBayleaf = async (obligations: readonly HttpObligation[], opts: HttpComposeOptions = {}): Promise<HttpKernelBatchResult> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const module = "HttpProjectObligations"
  const result = obligations.some((ob, idx) => buildMember(ob, idx) !== undefined)
    ? await runFrameworkKernel("http/MiddlewareAuthKernel", module, buildHttpBatchModule(module, obligations), "http/middleware-auth-kernel", opts)
    : undefined
  obligations.forEach((ob, idx) => {
    const member = result === undefined ? undefined : findBayleafMember(result.members, methodNameFor(ob, idx), module)
    const checked = looksGuard(ob) ? recordGuard(ob, proved, findings) : recordSource(ob, member, result?.reason, proved, findings)
    if (checked) coveredRuleIds.add(ob.ruleId)
  })
  return { ...(result === undefined ? {} : { result }), findings, proved, coveredRuleIds }
}
