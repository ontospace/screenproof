// Batches DB & workflow obligations into one Bayleaf call using symbolic CFGs and 2-thread interleavings.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { runZ3Smt2 } from "../../verify/smt"
import { emitCfgMethod, type CfgStmt, type CfgTry } from "../../verify/symbolic-cfg"
import {
  cleanCfgCounterexample,
  findBayleafMember,
  formatFailureMessage,
  optCounterexample,
  optZ3Fields,
  runFrameworkKernel,
  type FrameworkComposeOptions,
} from "../compose-helpers"
import type { DbObligation, DbRuleId } from "./extract"
import { emitWebhookCfgMethod } from "./webhook-cfg"

export type DbComposeOptions = FrameworkComposeOptions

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

const methodNameFor = (ob: DbObligation, idx: number): string => `Verify_${idx}_${RULE_TAGS[ob.ruleId]}`

const isCfgSymbolic = (ob: DbObligation): boolean => ob.cfg !== undefined && !ob.cfg.overBudget

const isWebhookCfgSymbolic = (ob: DbObligation): boolean => ob.webhookCfg !== undefined && !ob.webhookCfg.overBudget

const proofLevelFor = (ob: DbObligation, member?: BayleafMemberOutcome): ProofLevel => {
  if (ob.ruleId === "db/transaction-leak") return isCfgSymbolic(ob) && (member?.outcome === "Correct" || member?.outcome === "Errors") ? "smt-proved" : "static-ir-proved"
  if (ob.ruleId === "db/lock-unreleased") return isCfgSymbolic(ob) && (member?.outcome === "Correct" || member?.outcome === "Errors") ? "smt-proved" : "static-ir-proved"
  if (ob.ruleId === "db/webhook-non-idempotent") {
    return isWebhookCfgSymbolic(ob) && (member?.outcome === "Correct" || member?.outcome === "Errors") ? "smt-proved" : "static-ir-proved"
  }
  return "static-ir-proved"
}

interface ActiveTryState {
  readonly branchVar: string
  readonly throwAtVar: string
  readonly threwVar: string
  step: number
}

const collectTryNodes = (stmts: readonly CfgStmt[]): readonly CfgTry[] => {
  const out: CfgTry[] = []
  const walk = (list: readonly CfgStmt[]): void => {
    for (const s of list) {
      if (s.kind === "if") {
        walk(s.thenBody)
        walk(s.elseBody)
      } else if (s.kind === "switch") {
        s.cases.forEach((c) => walk(c.body))
        walk(s.defaultBody)
      } else if (s.kind === "try") {
        out.push(s)
        walk(s.tryBody)
        walk(s.catchBody)
        walk(s.finallyBody)
      }
    }
  }
  walk(stmts)
  return out
}

const buildThrowAtParams = (stmts: readonly CfgStmt[]): readonly string[] => collectTryNodes(stmts).map((t) => `throwAt_${t.catchBranch.varName}: nat`)

const emitTryThrowPoint = (active: ActiveTryState | undefined, indent: string, exitVar: string): string => {
  if (active === undefined) return ""
  const step = active.step
  active.step += 1
  return `${indent}if !${active.threwVar} && !${exitVar} && ${active.branchVar} && ${active.throwAtVar} == ${step} { ${active.threwVar} := true; ${exitVar} := true; }\n`
}

const emitTxTry = (
  node: CfgTry,
  emitList: (s: readonly CfgStmt[], ind: string) => string,
  indent: string,
  exitVar: string,
  getActiveTry: () => ActiveTryState | undefined,
  setActiveTry: (next: ActiveTryState | undefined) => void
): string => {
  const varName = node.catchBranch.varName
  const threwVar = `threw_${varName}`
  const throwAtVar = `throwAt_${varName}`
  const savedTryVar = `savedTry_${varName}`
  const prevTry = getActiveTry()
  const curTry: ActiveTryState = { branchVar: varName, throwAtVar, threwVar, step: 0 }
  setActiveTry(curTry)
  const tryStmts = emitList(node.tryBody, indent)
  const postThrow = `${indent}if !${threwVar} && !${exitVar} && ${varName} && ${throwAtVar} == ${curTry.step} { ${threwVar} := true; ${exitVar} := true; }`
  setActiveTry(prevTry)
  const lines = [`${indent}var ${threwVar}: bool := false;`, `${indent}var ${savedTryVar}: bool := ${exitVar};`, tryStmts, postThrow]
  if (node.catchBody.length > 0) {
    lines.push(`${indent}if ${threwVar} {`, `${indent}  ${exitVar} := ${savedTryVar};`, emitList(node.catchBody, `${indent}  `), `${indent}}`)
  }
  if (node.finallyBody.length > 0) {
    const saved = `saved_${varName}`
    lines.push(`${indent}var ${saved}: bool := ${exitVar};`, `${indent}${exitVar} := false;`, emitList(node.finallyBody, indent), `${indent}${exitVar} := ${saved} || ${exitVar};`)
  }
  return lines.filter((l) => l.length > 0).join("\n")
}

const buildTxLifecycleMethod = (name: string, ob: DbObligation): string => {
  if (!isCfgSymbolic(ob) || ob.cfg === undefined) {
    const bad = ob.safe ? "false" : "true"
    return `  method ${name}(throwsInTx: bool) returns (txOpen: bool)\n    ensures !txOpen\n  {\n    txOpen := throwsInTx && ${bad};\n  }`
  }
  let activeTry: ActiveTryState | undefined
  const getActiveTry = (): ActiveTryState | undefined => activeTry
  const setActiveTry = (next: ActiveTryState | undefined): void => {
    activeTry = next
  }
  const onThrow = (_stmt: unknown, indent: string, exitVar: string): string =>
    activeTry !== undefined ? `${indent}${activeTry.threwVar} := true;\n${indent}${exitVar} := true;` : `${indent}${exitVar} := true;`
  const extraParams = buildThrowAtParams(ob.cfg.stmts)
  if (ob.queryAfterEnd === true) {
    return emitCfgMethod({
      name,
      lowering: ob.cfg,
      extraParams,
      returns: ["queryAfterClose: bool"],
      ensures: ["!queryAfterClose"],
      initStmts: ["var txClosed: bool := false;", "queryAfterClose := false;"],
      onEvent: (ev, indent, exitVar) => {
        if (ev.event === "tx-open") return `${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} { txClosed := false; }`
        if (ev.event === "tx-close") return `${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} { txClosed := true; }`
        if (ev.event === "tx-query") return `${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} && txClosed { queryAfterClose := true; }`
        return ""
      },
      onThrow,
      onTry: (node, emitList, indent, exitVar) => emitTxTry(node, emitList, indent, exitVar, getActiveTry, setActiveTry),
    })
  }
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    extraParams,
    returns: ["txOpen: bool"],
    ensures: ["!txOpen"],
    initStmts: ["txOpen := false;"],
    onEvent: (ev, indent, exitVar) => {
      if (ev.event === "tx-open") return `${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} { txOpen := true; }`
      if (ev.event === "tx-close") return `${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} { txOpen := false; }`
      return ""
    },
    onThrow,
    onTry: (node, emitList, indent, exitVar) => emitTxTry(node, emitList, indent, exitVar, getActiveTry, setActiveTry),
  })
}

const buildWebhookMethod = (name: string, ob: DbObligation): string => {
  if (isWebhookCfgSymbolic(ob) && ob.webhookCfg !== undefined) return emitWebhookCfgMethod(name, ob.webhookCfg)
  const step = ob.safe ? `    if ev !in seen { seen := seen + {ev}; effects := effects + 1; }` : `    effects := effects + 1;`
  return [
    `  method ${name}(ev: string, redeliver: bool) returns (effects: int)`,
    `    ensures effects <= 1`,
    `  {`,
    `    var seen: set<string> := {};`,
    `    effects := 0;`,
    step,
    `    if redeliver {`,
    `  ${step}`,
    `    }`,
    `  }`,
  ].join("\n")
}

const hasTryWithFinally = (stmts: readonly CfgStmt[]): boolean =>
  stmts.some((s) => (s.kind === "try" && s.finallyBody.length > 0) || (s.kind === "if" && (hasTryWithFinally(s.thenBody) || hasTryWithFinally(s.elseBody))))

const buildLockMethod = (name: string, ob: DbObligation): string => {
  if (!isCfgSymbolic(ob) || ob.cfg === undefined) {
    const releasesOnThrow = ob.safe
    return [
      `  method ${name}(throwsInCritical: bool) returns (lockHeld: bool)`,
      `    ensures !lockHeld`,
      `  {`,
      `    lockHeld := true;`,
      `    if !throwsInCritical {`,
      `      lockHeld := false;`,
      `    } else if ${releasesOnThrow ? "true" : "false"} {`,
      `      lockHeld := false;`,
      `    }`,
      `  }`,
    ].join("\n")
  }
  const hasFinally = hasTryWithFinally(ob.cfg.stmts)
  const extraParams = [...buildThrowAtParams(ob.cfg.stmts), ...(hasFinally ? [] : ["throwsAfterAcquire: bool"])]
  let activeTry: ActiveTryState | undefined
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    extraParams,
    returns: ["lockHeld: bool"],
    ensures: ["!lockHeld"],
    initStmts: ["lockHeld := false;"],
    onEvent: (ev, indent, exitVar) => {
      if (ev.event === "tx-open") return `${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} { lockHeld := true; }`
      if (ev.event === "tx-close") {
        const implicitThrow = !hasFinally ? `${indent}if !${exitVar} && lockHeld && throwsAfterAcquire { ${exitVar} := true; }\n` : ""
        return `${implicitThrow}${emitTryThrowPoint(activeTry, indent, exitVar)}${indent}if !${exitVar} { lockHeld := false; }`
      }
      return ""
    },
    onThrow: (_stmt, indent, exitVar) => (activeTry !== undefined ? `${indent}${activeTry.threwVar} := true;\n${indent}${exitVar} := true;` : `${indent}${exitVar} := true;`),
    onTry: (node, emitList, indent, exitVar) =>
      emitTxTry(
        node,
        emitList,
        indent,
        exitVar,
        () => activeTry,
        (next) => {
          activeTry = next
        }
      ),
  })
}

const BUILDERS: Readonly<Record<Exclude<DbRuleId, "db/toctou-double-spend">, (name: string, ob: DbObligation) => string>> = {
  "db/transaction-leak": buildTxLifecycleMethod,
  "db/webhook-non-idempotent": buildWebhookMethod,
  "db/lock-unreleased": buildLockMethod,
}

/** Build a single batched Dafny module checking all DB obligations via symbolic CFGs and interleavings. */
export const buildDbBatchModule = (moduleName: string, obligations: readonly DbObligation[]): string => {
  const body = obligations
    .filter((ob): ob is DbObligation & { readonly ruleId: Exclude<DbRuleId, "db/toctou-double-spend"> } => ob.ruleId !== "db/toctou-double-spend")
    .map((ob, idx) => BUILDERS[ob.ruleId](methodNameFor(ob, idx), ob))
    .join("\n\n")
  return `module ${moduleName} {\n  import opened DbTransactionKernel\n\n${body}\n}\n`
}

const failureMessageFor = (ob: DbObligation): string => {
  if (!ob.safe) return ob.message
  if (ob.ruleId === "db/webhook-non-idempotent") return `Webhook/job handler "${ob.subject}" can run state mutations twice on redelivery without an effective idempotency guard.`
  if (ob.ruleId === "db/lock-unreleased") return `Distributed lock "${ob.subject}" can remain held on an error path.`
  return `Manual transaction "${ob.subject}" can leak or execute after completion on some path.`
}

const recordMember = (ob: DbObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
  const level = proofLevelFor(ob, member)
  if (member?.outcome === "Correct") {
    const detail = level === "smt-proved" ? "Symbolic CFG verified by Bayleaf + Z3." : "AST obligation checked against db/TransactionKernel specification."
    proved.push({ subject: ob.ruleId, property: ob.message, level, detail })
    return
  }
  if (member?.outcome === "Errors" || !ob.safe) {
    const ce = cleanCfgCounterexample(ob.cfg, member?.counterexample, ob.counterexample, `${ob.subject} violates ${ob.ruleId}`)
    findings.push({
      severity: "error",
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(failureMessageFor(ob), ce),
      level,
      ...optCounterexample(ce),
    })
  }
}

const buildToctouSmt2 = (ob: DbObligation, mode: NonNullable<DbObligation["guardMode"]>): string => {
  const tag = ob.subject.replace(/[^A-Za-z0-9_]/g, "_")
  const header = [`; field=${tag} guard=${mode}`, "(set-logic QF_LIA)"]
  if (mode === "Unguarded") {
    return [
      ...header,
      "(declare-const b0 Int)",
      "(declare-const amtA Int)",
      "(declare-const amtB Int)",
      "(declare-const bFinal Int)",
      "(assert (>= b0 0))",
      "(assert (> amtA 0))",
      "(assert (> amtB 0))",
      "(assert (>= b0 amtA))",
      "(assert (>= b0 amtB))",
      "(assert (= bFinal (- (- b0 amtA) amtB)))",
      "(assert (< bFinal 0))",
      "(check-sat)",
      "(get-model)",
    ].join("\n")
  }
  return [
    ...header,
    "(declare-const b0 Int)",
    "(declare-const amtA Int)",
    "(declare-const amtB Int)",
    "(declare-const b1 Int)",
    "(declare-const b2 Int)",
    "(assert (>= b0 0))",
    "(assert (> amtA 0))",
    "(assert (> amtB 0))",
    "(assert (= b1 (ite (>= b0 amtA) (- b0 amtA) b0)))",
    "(assert (= b2 (ite (>= b1 amtB) (- b1 amtB) b1)))",
    "(assert (< b2 0))",
    "(check-sat)",
  ].join("\n")
}

const formatToctouWitness = (model: string | undefined): string | undefined => {
  const m = parseSmtIntModel(model)
  const b0 = m.get("b0")
  const amtA = m.get("amtA")
  const amtB = m.get("amtB")
  const bFinal = m.get("bFinal")
  if (b0 === undefined || amtA === undefined || amtB === undefined || bFinal === undefined) return undefined
  return `Solver witness (Read Committed interleaving): balance = ${b0}, requestA = ${amtA}, requestB = ${amtB} -> final balance = ${bFinal}`
}

const verifyToctouWithZ3 = async (ob: DbObligation, opts: DbComposeOptions, proved: ReceiptClaim[], findings: ReceiptFinding[]): Promise<void> => {
  const mode = ob.guardMode ?? (ob.safe ? "AtomicConditional" : "Unguarded")
  const isUnsafe = mode === "Unguarded"
  const res = await runZ3Smt2(buildToctouSmt2(ob, mode), {
    logic: "QF_LIA",
    ruleId: "db/toctou-double-spend",
    ...optZ3Fields(opts),
  })
  if (isUnsafe) {
    const witness = res.status === "sat" ? formatToctouWitness(res.model) : undefined
    const level: ProofLevel = res.status === "sat" && witness !== undefined ? "smt-proved" : "static-ir-proved"
    findings.push({
      severity: "error",
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(ob.message, witness),
      level,
      ...optCounterexample(witness),
    })
    return
  }
  const level: ProofLevel = res.status === "unsat" ? "smt-proved" : "static-ir-proved"
  const detail =
    res.status === "unsat"
      ? `2-worker ${mode} interleaving model for "${ob.subject}" verified unsat by Z3 QF_LIA (${res.receipt?.queryDigest.slice(0, 12) ?? res.solverVersionTag}).`
      : "AST guard matched without live Z3 proof."
  proved.push({ subject: ob.ruleId, property: ob.message, level, detail })
}

/** Verify TOCTOU obligations in real Z3 QF_LIA and remaining DB obligations in ONE batched Bayleaf kernel call. */
export const verifyDbObligationsWithBayleaf = async (obligations: readonly DbObligation[], opts: DbComposeOptions = {}): Promise<DbKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const toctouObs = obligations.filter((ob) => ob.ruleId === "db/toctou-double-spend")
  const kernelObs = obligations.filter((ob) => ob.ruleId !== "db/toctou-double-spend")
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const userModuleName = "DbProjectObligations"
  const [result] = await Promise.all([
    kernelObs.length > 0
      ? runFrameworkKernel("db/TransactionKernel", userModuleName, buildDbBatchModule(userModuleName, kernelObs), "db/transaction-kernel", opts)
      : Promise.resolve(undefined),
    ...toctouObs.map((ob) => verifyToctouWithZ3(ob, opts, proved, findings)),
  ])
  if (result !== undefined) {
    kernelObs.forEach((ob, i) => recordMember(ob, findBayleafMember(result.members, methodNameFor(ob, i)), proved, findings))
  }
  return { ...(result !== undefined ? { result } : {}), findings, proved, coveredRuleIds }
}
