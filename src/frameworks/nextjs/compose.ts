// Batches Next.js Server obligations into one Bayleaf call using symbolic CFGs and tenant-key set checks.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { dafnyStringSet, emitCfgMethod, type CfgIf, type CfgStmt, type CfgTry } from "../../verify/symbolic-cfg"
import { cleanCfgCounterexample, findBayleafMember, formatFailureMessage, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { NextjsObligation, NextjsRuleId } from "./extract"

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

const RULE_SEVERITY: Readonly<Record<NextjsRuleId, ReceiptFinding["severity"]>> = {
  "nextjs/server-action-auth": "error",
  "nextjs/cache-tenant-isolation": "error",
  "nextjs/redirect-swallowed": "error",
  "nextjs/route-handler-auth": "warning",
}

const methodNameFor = (ob: NextjsObligation, idx: number): string => `Verify_${idx}_${RULE_TAGS[ob.ruleId]}`

const isSymbolicCfg = (ob: NextjsObligation): boolean => ob.cfg !== undefined && !ob.cfg.overBudget

const proofLevelFor = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined): ProofLevel => {
  if (member?.outcome === "Correct" || member?.outcome === "Errors") {
    if (ob.ruleId === "nextjs/cache-tenant-isolation" || isSymbolicCfg(ob)) return "smt-proved"
  }
  return "static-ir-proved"
}

const emitAuthIf = (node: CfgIf, emitList: (s: readonly CfgStmt[], ind: string) => string, indent: string, exitVar: string): string => {
  const thenPrefix = node.branch.role === "auth-guard-positive" ? `${indent}  if !${exitVar} { authChecked := true; }\n` : ""
  const elsePrefix = node.branch.role === "auth-guard-negated" ? `${indent}  if !${exitVar} { authChecked := true; }\n` : ""
  const lines = [`${indent}if ${node.branch.varName} {`, `${thenPrefix}${emitList(node.thenBody, `${indent}  `)}`]
  if (node.elseBody.length > 0 || elsePrefix.length > 0) {
    lines.push(`${indent}} else {`, `${elsePrefix}${emitList(node.elseBody, `${indent}  `)}`)
  }
  lines.push(`${indent}}`)
  return lines.join("\n")
}

const buildAuthCfgMethod = (name: string, ob: NextjsObligation): string => {
  if (!isSymbolicCfg(ob) || ob.cfg === undefined) {
    const authInit = ob.safe ? "true" : "false"
    return `  method ${name}(hasWrite: bool) returns (mutatedWithoutAuth: bool)\n    ensures !mutatedWithoutAuth\n  {\n    var authChecked: bool := ${authInit};\n    mutatedWithoutAuth := hasWrite && !authChecked;\n  }`
  }
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    returns: ["mutatedWithoutAuth: bool"],
    ensures: ["!mutatedWithoutAuth"],
    initStmts: ["var authChecked: bool := false;", "mutatedWithoutAuth := false;"],
    onEvent: (ev, indent, exitVar) => {
      if (ev.event === "signal-throw") return `${indent}${exitVar} := true;`
      if (ev.event === "auth-check") return `${indent}if !${exitVar} { authChecked := true; }`
      if (ev.event === "db-write") return `${indent}if !${exitVar} && !authChecked { mutatedWithoutAuth := true; }`
      return ""
    },
    onIf: (node, emitList, indent, exitVar) => emitAuthIf(node, emitList, indent, exitVar),
  })
}

const buildCacheTenantMethod = (name: string, ob: NextjsObligation): string => {
  const bodyRefs = dafnyStringSet(ob.tenantRefs ?? (ob.safe ? [] : ["tenantId"]))
  const keyedRefs = dafnyStringSet(ob.keyedRefs ?? [])
  return [
    `  method ${name}(t1: int, t2: int, routeId: nat, extraKey: nat, payload: int) returns (leaked: bool)`,
    `    requires t1 >= 0 && t2 >= 0 && t1 != t2`,
    `    ensures !leaked`,
    `  {`,
    `    var bodyTenantRefs: set<string> := ${bodyRefs};`,
    `    var keyedParams: set<string> := ${keyedRefs};`,
    `    var keyIncludesTenant := (bodyTenantRefs - keyedParams) == {};`,
    `    var writeKey := CacheKey(routeId, if keyIncludesTenant then Some(t1) else None, extraKey);`,
    `    var readKey := CacheKey(routeId, if keyIncludesTenant then Some(t2) else None, extraKey);`,
    `    var s0 := InitCacheState();`,
    `    var s1 := StepCache(s0, Put(writeKey, CacheEntry(t1, payload, 0, {})));`,
    `    var s2 := StepCache(s1, Get(readKey, t2));`,
    `    leaked := s2.crossTenantReads > 0;`,
    `  }`,
  ].join("\n")
}

const emitSignalCatch = (
  node: CfgTry,
  emitList: (s: readonly CfgStmt[], ind: string) => string,
  indent: string,
  exitVar: string,
  setCatchVar: (name: string | undefined) => void
): string => {
  const lines = [emitList(node.tryBody, indent)]
  if (node.catchBody.length > 0) {
    const rVar = `rethrown_${node.catchBranch.varName}`
    setCatchVar(rVar)
    const catchStmts = emitList(node.catchBody, `${indent}  `)
    setCatchVar(undefined)
    lines.push(
      `${indent}if signalThrown {`,
      `${indent}  var ${rVar}: bool := false;`,
      catchStmts,
      `${indent}  if !${rVar} { signalSwallowed := true; }`,
      `${indent}  signalThrown := false;`,
      `${indent}}`
    )
  }
  if (node.finallyBody.length > 0) {
    const saved = `saved_${node.catchBranch.varName}`
    lines.push(`${indent}var ${saved}: bool := ${exitVar};`, `${indent}${exitVar} := false;`, emitList(node.finallyBody, indent), `${indent}${exitVar} := ${saved} || ${exitVar};`)
  }
  return lines.filter((l) => l.length > 0).join("\n")
}

const buildRedirectCfgMethod = (name: string, ob: NextjsObligation): string => {
  if (!isSymbolicCfg(ob) || ob.cfg === undefined || ob.targetLine === undefined) {
    const swallows = ob.catchMode === "SwallowsSignal"
    return `  method ${name}(sigFired: bool) returns (signalSwallowed: bool)\n    ensures !signalSwallowed\n  {\n    signalSwallowed := sigFired && ${swallows ? "true" : "false"};\n  }`
  }
  const target = ob.targetLine
  let catchRethrowVar: string | undefined
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    returns: ["signalSwallowed: bool"],
    ensures: ["!signalSwallowed"],
    initStmts: ["var signalThrown: bool := false;", "signalSwallowed := false;"],
    onEvent: (ev, indent, exitVar) => {
      if (ev.event === "signal-throw" && ev.line === target) return `${indent}if !${exitVar} { signalThrown := true; }`
      if (ev.event === "rethrow" && catchRethrowVar !== undefined) return `${indent}${catchRethrowVar} := true;`
      return ""
    },
    onThrow: (_stmt, indent, exitVar) => (catchRethrowVar !== undefined ? `${indent}${catchRethrowVar} := true;` : `${indent}${exitVar} := true;`),
    onTry: (node, emitList, indent, exitVar) =>
      emitSignalCatch(node, emitList, indent, exitVar, (v) => {
        catchRethrowVar = v
      }),
  })
}

const BUILDERS: Readonly<Record<NextjsRuleId, (name: string, ob: NextjsObligation) => string>> = {
  "nextjs/server-action-auth": buildAuthCfgMethod,
  "nextjs/cache-tenant-isolation": buildCacheTenantMethod,
  "nextjs/redirect-swallowed": buildRedirectCfgMethod,
  "nextjs/route-handler-auth": buildAuthCfgMethod,
}

/** Build a single batched Dafny module checking all Next.js obligations via symbolic CFGs and set checks. */
export const buildNextjsBatchModule = (moduleName: string, obligations: readonly NextjsObligation[]): string => {
  const body = obligations.map((ob, idx) => BUILDERS[ob.ruleId](methodNameFor(ob, idx), ob)).join("\n\n")
  return `module ${moduleName} {\n  import opened NextjsServerKernel\n\n${body}\n}\n`
}

const detailFor = (ob: NextjsObligation, level: ProofLevel): string => {
  if (level !== "smt-proved") return "AST obligation checked against nextjs/ServerKernel specification."
  return ob.ruleId === "nextjs/cache-tenant-isolation" ? "Cache tenant isolation verified against nextjs/ServerKernel by Bayleaf + Z3." : "Symbolic CFG verified by Bayleaf + Z3."
}

const recordMember = (ob: NextjsObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  const level = proofLevelFor(ob, member)
  if (member?.outcome === "Correct") {
    proved.push({ subject: ob.ruleId, property: ob.message, level, detail: detailFor(ob, level) })
    return
  }
  if (member?.outcome === "Errors" || !ob.safe) {
    const ce = cleanCfgCounterexample(ob.cfg, member?.counterexample, ob.counterexample, `${ob.subject} violates ${ob.ruleId}`)
    findings.push({
      severity: RULE_SEVERITY[ob.ruleId],
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(ob.message, ce),
      level,
      ...optCounterexample(ce),
    })
  }
}

/** Verify all extracted Next.js Server obligations in ONE batched Bayleaf kernel call. */
export const verifyNextjsObligationsWithBayleaf = async (obligations: readonly NextjsObligation[], opts: NextjsComposeOptions = {}): Promise<NextjsKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const userModuleName = "NextjsProjectObligations"
  const result = await runFrameworkKernel("nextjs/ServerKernel", userModuleName, buildNextjsBatchModule(userModuleName, obligations), "nextjs/server-kernel", opts)
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  obligations.forEach((ob, i) => recordMember(ob, findBayleafMember(result.members, methodNameFor(ob, i)), proved, findings))
  return { result, findings, proved, coveredRuleIds }
}
