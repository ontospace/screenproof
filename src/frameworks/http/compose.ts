// Batches HTTP server obligations into one Bayleaf call using symbolic CFGs and guard lemmas.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { emitCfgMethod, type CfgIf, type CfgStmt } from "../../verify/symbolic-cfg"
import { cleanCfgCounterexample, findBayleafMember, formatFailureMessage, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { HttpAstObligation } from "./extract"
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

const PUBLIC_RULES = new Set<string>(["http/double-response", "http/unauthenticated-mutation", "http/ssrf-url-bypass", "http/path-traversal-bypass"])

const methodNameFor = (ob: HttpObligation, idx: number): string => `Verify_${idx}_${RULE_TAGS[ob.ruleId]}`

const hasSymbolicCfg = (ob: HttpObligation): ob is HttpAstObligation & { readonly cfg: NonNullable<HttpAstObligation["cfg"]> } =>
  "cfg" in ob && ob.cfg !== undefined && !ob.cfg.overBudget

const buildDoubleRespMethod = (name: string, ob: HttpObligation): string => {
  if (!hasSymbolicCfg(ob)) {
    const sends = ob.safe ? 1 : 2
    return `  method ${name}(takeBranch: bool) returns (sentCount: int)\n    ensures sentCount <= 1\n  {\n    sentCount := if takeBranch then ${sends} else 1;\n  }`
  }
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    returns: ["sentCount: int"],
    ensures: ["sentCount <= 1"],
    initStmts: ["sentCount := 0;"],
    onEvent: (ev, indent, exitVar) => (ev.event === "res-send" ? `${indent}if !${exitVar} { sentCount := sentCount + 1; }` : ""),
  })
}

const emitHttpAuthIf = (node: CfgIf, emitList: (s: readonly CfgStmt[], ind: string) => string, indent: string): string => {
  const thenPrefix = node.branch.role === "auth-guard-positive" ? `${indent}  authChecked := true;\n` : ""
  const elsePrefix = node.branch.role === "auth-guard-negated" ? `${indent}  authChecked := true;\n` : ""
  const lines = [`${indent}if ${node.branch.varName} {`, `${thenPrefix}${emitList(node.thenBody, `${indent}  `)}`]
  if (node.elseBody.length > 0 || elsePrefix.length > 0) {
    lines.push(`${indent}} else {`, `${elsePrefix}${emitList(node.elseBody, `${indent}  `)}`)
  }
  lines.push(`${indent}}`)
  return lines.join("\n")
}

const buildAuthMutMethod = (name: string, ob: HttpObligation): string => {
  const initAuth = "hasMiddlewareAuth" in ob && ob.hasMiddlewareAuth === true
  if (!hasSymbolicCfg(ob)) {
    const fallbackAuth = initAuth || ob.safe
    return `  method ${name}(performsWrite: bool) returns (mutatedWithoutAuth: bool)\n    ensures !mutatedWithoutAuth\n  {\n    var authChecked: bool := ${fallbackAuth ? "true" : "false"};\n    mutatedWithoutAuth := performsWrite && !authChecked;\n  }`
  }
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    returns: ["mutatedWithoutAuth: bool"],
    ensures: ["!mutatedWithoutAuth"],
    initStmts: [`var authChecked: bool := ${initAuth ? "true" : "false"};`, "mutatedWithoutAuth := false;"],
    onEvent: (ev, indent, exitVar) => {
      if (ev.event === "auth-check") return `${indent}if !${exitVar} { authChecked := true; }`
      if (ev.event === "db-write") return `${indent}if !${exitVar} && !authChecked { mutatedWithoutAuth := true; }`
      return ""
    },
    onIf: (node, emitList, indent) => emitHttpAuthIf(node, emitList, indent),
  })
}

const buildGuardLemma = (name: string, ruleId: HttpObligation["ruleId"], safe: boolean): string => {
  if (ruleId === "http/path-traversal-bypass") {
    return safe
      ? `  lemma ${name}(base: seq<int>, target: seq<int>)\n    requires CanonicalPathContained(base, target)\n    ensures HasNoDotDot(target) && IsSegmentPrefix(base, ResolvePath(target))\n  { CanonicalPathEnforcesContainment(base, target); }`
      : `  lemma ${name}(base: seq<int>, target: seq<int>)\n    requires IsSegmentPrefix(base, target)\n    ensures CanonicalPathContained(base, target)\n  {}`
  }
  return safe
    ? `  lemma ${name}(u: ParsedUrl, allowlist: set<nat>)\n    requires CanonicalOriginAllowed(u, allowlist)\n    ensures u.scheme == HTTPS && u.userinfo.None? && u.host in allowlist\n  { CanonicalOriginEnforcesAllowlist(u, allowlist); }`
    : `  lemma ${name}(u: ParsedUrl, trusted: nat)\n    requires 0 < trusted < HOST_SPOOF_BASE && NaivePrefixAllows(u, trusted)\n    ensures CanonicalOriginAllowed(u, {trusted})\n  {}`
}

const safeNum = (v: number | undefined, fallback: number): number => (v !== undefined ? v : fallback)
const buildErrorOrderLemma = (name: string, ob: HttpObligation): string => {
  const errIdx = "errOrder" in ob ? safeNum(ob.errOrder, 0) : 0
  const lastIdx = "lastRouteOrder" in ob ? safeNum(ob.lastRouteOrder, 1) : 1
  return `  lemma ${name}()\n    ensures ErrorHandlerCoversAllRoutes(${errIdx}, ${lastIdx})\n  {}`
}

const buildMember = (ob: HttpObligation, idx: number): string => {
  const name = methodNameFor(ob, idx)
  if (ob.ruleId === "http/double-response") return buildDoubleRespMethod(name, ob)
  if (ob.ruleId === "http/unauthenticated-mutation") return buildAuthMutMethod(name, ob)
  if (ob.ruleId === "http/error-middleware-order") return buildErrorOrderLemma(name, ob)
  return buildGuardLemma(name, ob.ruleId, ob.safe)
}

/** Build a single batched Dafny module checking all HTTP obligations against `HttpMiddlewareAuthKernel`. */
export const buildHttpBatchModule = (moduleName: string, obligations: readonly HttpObligation[]): string => {
  const body = obligations.map((ob, idx) => buildMember(ob, idx)).join("\n\n")
  return `module ${moduleName} {\n  import opened HttpMiddlewareAuthKernel\n\n${body}\n}\n`
}

const cleanCounterexample = (ob: HttpObligation, member: BayleafMemberOutcome | undefined): string | undefined =>
  cleanCfgCounterexample(hasSymbolicCfg(ob) ? ob.cfg : undefined, member?.counterexample, ob.counterexample, `${ob.symbol} violates ${ob.ruleId}`)

const proofLevelForHttpOb = (ob: HttpObligation, member: BayleafMemberOutcome | undefined): ProofLevel => {
  if ("proofLevel" in ob && ob.proofLevel === "smt-proved") return "smt-proved"
  if (member?.outcome === "Correct" || member?.outcome === "Errors") {
    if (ob.ruleId === "http/error-middleware-order" || hasSymbolicCfg(ob)) return "smt-proved"
  }
  return "static-ir-proved"
}

const detailForHttpOb = (ob: HttpObligation, level: ProofLevel): string => {
  if ("proofLevel" in ob && ob.proofLevel === "smt-proved") return "Verified via Z3 QF_S string solver."
  if (level !== "smt-proved") return "AST obligation checked against http/MiddlewareAuthKernel specification."
  return ob.ruleId === "http/error-middleware-order"
    ? "Error middleware order verified against http/MiddlewareAuthKernel by Bayleaf + Z3."
    : "Symbolic CFG verified by Bayleaf + Z3."
}

const recordMember = (ob: HttpObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  if (!PUBLIC_RULES.has(ob.ruleId)) return
  const level = proofLevelForHttpOb(ob, member)
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level, detail: detailForHttpOb(ob, level) })
    return
  }
  if (member?.outcome === "Errors" || !ob.safe) {
    const ce = cleanCounterexample(ob, member)
    findings.push({ severity: "error", code: ob.ruleId, location: `${ob.file}:${ob.line}`, message: formatFailureMessage(ob.message, ce), level, ...optCounterexample(ce) })
  }
}

/** Verify all extracted HTTP server obligations in ONE batched Bayleaf kernel call. */
export const verifyHttpObligationsWithBayleaf = async (obligations: readonly HttpObligation[], opts: HttpComposeOptions = {}): Promise<HttpKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId).filter((r) => PUBLIC_RULES.has(r)))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "HttpProjectObligations"
  const result = await runFrameworkKernel("http/MiddlewareAuthKernel", userModuleName, buildHttpBatchModule(userModuleName, obligations), "http/middleware-auth-kernel", opts)
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findBayleafMember(result.members, methodNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
