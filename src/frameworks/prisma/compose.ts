// Batches Prisma obligations into Bayleaf kernel proofs and Z3 QF_LIA race verification.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { runZ3Smt2 } from "../../verify/smt"
import { dafnyStringSet, emitCfgMethod } from "../../verify/symbolic-cfg"
import {
  cleanCfgCounterexample,
  findBayleafMember,
  formatFailureMessage,
  optCounterexample,
  optZ3Fields,
  runFrameworkKernel,
  type FrameworkComposeOptions,
} from "../compose-helpers"
import type { PrismaObligation, PrismaRuleId } from "./extract"

export type PrismaComposeOptions = FrameworkComposeOptions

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

const methodNameFor = (ob: PrismaObligation, idx: number): string => `Verify_${idx}_${RULE_TAGS[ob.ruleId]}`

const isCfgSymbolic = (ob: PrismaObligation): boolean => ob.cfg !== undefined && !ob.cfg.overBudget

const proofLevelFor = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined): ProofLevel => {
  if (member?.outcome === "Correct" || member?.outcome === "Errors") {
    if (ob.ruleId === "prisma/tx-client-escape") return isCfgSymbolic(ob) ? "smt-proved" : "static-ir-proved"
    return "smt-proved"
  }
  return "static-ir-proved"
}

const buildTxEscapeMethod = (name: string, ob: PrismaObligation): string => {
  if (!isCfgSymbolic(ob) || ob.cfg === undefined) {
    const usesOuter = ob.safe ? "false" : "true"
    return `  method ${name}(runsOp: bool) returns (escaped: bool)\n    ensures !escaped\n  {\n    escaped := runsOp && ${usesOuter};\n  }`
  }
  return emitCfgMethod({
    name,
    lowering: ob.cfg,
    returns: ["escaped: bool"],
    ensures: ["!escaped"],
    initStmts: ["escaped := false;"],
    onEvent: (ev, indent, exitVar) => (ev.event === "tx-escape" ? `${indent}if !${exitVar} { escaped := true; }` : ""),
  })
}

const buildTenantScopeMethod = (name: string, ob: PrismaObligation): string => {
  const whereItems =
    ob.tenantScopeMode === "UnscopedTenant"
      ? (ob.whereKeys ?? []).filter((k) => !(ob.tenantFields ?? ["tenantId"]).includes(k) && !(ob.compositeKeys ?? []).includes(k))
      : (ob.whereKeys ?? (ob.safe ? ["tenantId"] : ["id"]))
  const whereSet = dafnyStringSet(whereItems)
  const tenantSet = dafnyStringSet(ob.tenantFields ?? ["tenantId"])
  const compositeSet = dafnyStringSet(ob.compositeKeys ?? [])
  return [
    `  method ${name}(t1: nat, t2: nat, row1Id: nat, row2Id: nat, uk1: int, uk2: int, initVal: int, newVal: int) returns (foreignAffected: bool)`,
    `    requires t1 != t2 && row1Id != row2Id && initVal != newVal`,
    `    ensures !foreignAffected`,
    `  {`,
    `    var whereKeys: set<string> := ${whereSet};`,
    `    var tenantKeys: set<string> := ${tenantSet};`,
    `    var compositeKeys: set<string> := ${compositeSet};`,
    `    var table: map<nat, TenantRow> := map[row1Id := TenantRow(row1Id, t1, uk1, initVal), row2Id := TenantRow(row2Id, t2, uk2, initVal)];`,
    `    var w: WhereClause := if (whereKeys * compositeKeys != {}) then CompositeUnique(t1, uk1) else if (whereKeys * tenantKeys != {}) then TenantScoped(t1) else Unscoped;`,
    `    var after := ApplyMutation(table, w, newVal);`,
    `    if !w.Unscoped? {`,
    `      ScopedMutationProtectsAllForeignRows(table, w, newVal, row2Id);`,
    `    }`,
    `    foreignAffected := after[row2Id] != table[row2Id];`,
    `  }`,
  ].join("\n")
}

const buildSensitiveMethod = (name: string, ob: PrismaObligation): string => {
  const sensitiveArr = [...new Set(ob.sensitiveFields ?? ["passwordHash"])]
  const projectedArr = [...new Set(ob.projectedFields ?? [])]
  const allFields = [...new Set([...sensitiveArr, ...projectedArr])]
  const idOf = new Map(allFields.map((f, idx) => [f, idx]))
  const toNatSet = (items: readonly string[]): string => {
    const ids = [...new Set(items.map((f) => idOf.get(f)).filter((id): id is number => id !== undefined))]
    return ids.length === 0 ? "{}" : `{${ids.join(", ")}}`
  }
  const kind = ob.projectionKind ?? (ob.safe ? "omit" : "full")
  const projExpr = kind === "select" ? `Select(${toNatSet(projectedArr)})` : kind === "omit" || kind === "destructure" ? `Omit(${toNatSet(projectedArr)})` : `Full`
  return [
    `  method ${name}() returns (safe: bool)`,
    `    ensures safe`,
    `  {`,
    `    var modelFields: set<nat> := ${toNatSet(allFields)};`,
    `    var sensitive: set<nat> := ${toNatSet(sensitiveArr)};`,
    `    var proj: Projection := ${projExpr};`,
    `    safe := ExcludesSensitive(modelFields, sensitive, proj);`,
    `  }`,
  ].join("\n")
}

const BUILDERS: Readonly<Record<Exclude<PrismaRuleId, "prisma/find-then-create-race">, (name: string, ob: PrismaObligation) => string>> = {
  "prisma/tx-client-escape": buildTxEscapeMethod,
  "prisma/tenant-scope-missing": buildTenantScopeMethod,
  "prisma/sensitive-field-leak": buildSensitiveMethod,
}

/** Build a single batched Dafny module checking Prisma obligations against `PrismaKernel`. */
export const buildPrismaBatchModule = (moduleName: string, obligations: readonly PrismaObligation[]): string => {
  const body = obligations
    .filter((ob): ob is PrismaObligation & { readonly ruleId: Exclude<PrismaRuleId, "prisma/find-then-create-race"> } => ob.ruleId !== "prisma/find-then-create-race")
    .map((ob, idx) => BUILDERS[ob.ruleId](methodNameFor(ob, idx), ob))
    .join("\n\n")
  return `module ${moduleName} {\n  import opened PrismaKernel\n\n${body}\n}\n`
}

const buildRaceSmt2 = (ob: PrismaObligation, mode: NonNullable<PrismaObligation["createMode"]>): string => {
  const tag = ob.subject.replace(/[^A-Za-z0-9_]/g, "_")
  const header = [`; model=${tag} mode=${mode}`, "(set-logic QF_LIA)"]
  if (mode === "UnguardedFindThenCreate") {
    return [
      ...header,
      "(declare-const existsBefore Int)",
      "(declare-const w1Saw Int)",
      "(declare-const w2Saw Int)",
      "(declare-const w1Creates Int)",
      "(declare-const w2Creates Int)",
      "(declare-const totalCreates Int)",
      "(assert (= existsBefore 0))",
      "(assert (= w1Saw existsBefore))",
      "(assert (= w2Saw existsBefore))",
      "(assert (= w1Creates (ite (= w1Saw 0) 1 0)))",
      "(assert (= w2Creates (ite (= w2Saw 0) 1 0)))",
      "(assert (= totalCreates (+ w1Creates w2Creates)))",
      "(assert (> totalCreates 1))",
      "(check-sat)",
      "(get-model)",
    ].join("\n")
  }
  if (mode === "UniqueConstraintRetry") {
    return [
      ...header,
      "(declare-const existsBefore Int)",
      "(declare-const w1Creates Int)",
      "(declare-const existsAfterW1 Int)",
      "(declare-const w2Saw Int)",
      "(declare-const w2P2002Caught Int)",
      "(declare-const w2Creates Int)",
      "(declare-const totalCreates Int)",
      "(assert (or (= existsBefore 0) (= existsBefore 1)))",
      "(assert (= w1Creates (ite (= existsBefore 0) 1 0)))",
      "(assert (= existsAfterW1 (+ existsBefore w1Creates)))",
      "(assert (= w2Saw existsBefore))",
      "(assert (= w2P2002Caught (ite (and (= w2Saw 0) (= existsAfterW1 1)) 1 0)))",
      "(assert (= w2Creates (ite (and (= w2Saw 0) (= existsAfterW1 0)) 1 0)))",
      "(assert (= totalCreates (+ w1Creates w2Creates)))",
      "(assert (or (> totalCreates 1) (and (= w2P2002Caught 0) (= w2Saw 0) (= existsAfterW1 1))))",
      "(check-sat)",
    ].join("\n")
  }
  return [
    ...header,
    "(declare-const existsBefore Int)",
    "(declare-const w1Creates Int)",
    "(declare-const existsAfterW1 Int)",
    "(declare-const w2Creates Int)",
    "(declare-const totalCreates Int)",
    "(assert (or (= existsBefore 0) (= existsBefore 1)))",
    "(assert (= w1Creates (ite (= existsBefore 0) 1 0)))",
    "(assert (= existsAfterW1 (+ existsBefore w1Creates)))",
    "(assert (= w2Creates (ite (= existsAfterW1 0) 1 0)))",
    "(assert (= totalCreates (+ w1Creates w2Creates)))",
    "(assert (> totalCreates 1))",
    "(check-sat)",
  ].join("\n")
}

const formatRaceWitness = (model: string | undefined): string | undefined => {
  const m = parseSmtIntModel(model)
  const w1Saw = m.get("w1Saw")
  const w2Saw = m.get("w2Saw")
  const totalCreates = m.get("totalCreates")
  if (w1Saw === undefined || w2Saw === undefined || totalCreates === undefined) return undefined
  return `Solver witness (interleaved findUnique+create): w1Saw = ${w1Saw}, w2Saw = ${w2Saw} -> totalCreates = ${totalCreates}`
}

const verifyRaceWithZ3 = async (ob: PrismaObligation, opts: PrismaComposeOptions, proved: ReceiptClaim[], findings: ReceiptFinding[]): Promise<void> => {
  const mode = ob.createMode ?? (ob.safe ? "AtomicUpsert" : "UnguardedFindThenCreate")
  const isUnsafe = mode === "UnguardedFindThenCreate"
  const res = await runZ3Smt2(buildRaceSmt2(ob, mode), {
    logic: "QF_LIA",
    ruleId: "prisma/find-then-create-race",
    ...optZ3Fields(opts),
  })
  if (isUnsafe) {
    const witness = res.status === "sat" ? formatRaceWitness(res.model) : undefined
    const level: ProofLevel = res.status === "sat" && witness !== undefined ? "smt-proved" : "static-ir-proved"
    const ce = witness ?? ob.counterexample
    findings.push({
      severity: RULE_SEVERITY[ob.ruleId],
      code: ob.ruleId,
      location: `${ob.file}:${ob.line}`,
      message: formatFailureMessage(ob.message, ce),
      level,
      ...optCounterexample(ce),
    })
    return
  }
  const level: ProofLevel = res.status === "unsat" ? "smt-proved" : "static-ir-proved"
  const detail =
    res.status === "unsat"
      ? `2-worker ${mode} interleaving model for "${ob.subject}" verified unsat by Z3 QF_LIA (${res.receipt?.queryDigest.slice(0, 12) ?? res.solverVersionTag}).`
      : "AST concurrency guard matched without live Z3 proof."
  proved.push({ subject: ob.ruleId, property: ob.message, level, detail })
}

const detailFor = (ob: PrismaObligation, level: ProofLevel): string => {
  if (level !== "smt-proved") return "AST obligation checked against prisma/PrismaKernel specification."
  return ob.ruleId === "prisma/tx-client-escape" ? "Symbolic CFG verified by Bayleaf + Z3." : "Verified against prisma/PrismaKernel by Bayleaf + Z3."
}

const recordMember = (ob: PrismaObligation, member: BayleafMemberOutcome | undefined, proved: ReceiptClaim[], findings: ReceiptFinding[]): void => {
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

/** Verify Prisma race obligations in real Z3 QF_LIA and remaining obligations in ONE batched Bayleaf kernel call. */
export const verifyPrismaObligationsWithBayleaf = async (obligations: readonly PrismaObligation[], opts: PrismaComposeOptions = {}): Promise<PrismaKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds }
  const raceObs = obligations.filter((ob) => ob.ruleId === "prisma/find-then-create-race")
  const inconclusiveObs = obligations.filter((ob) => ob.inconclusive === true)
  const kernelObs = obligations.filter((ob) => ob.ruleId !== "prisma/find-then-create-race" && ob.inconclusive !== true)
  const findings: ReceiptFinding[] = inconclusiveObs.map((ob) => ({
    severity: "inconclusive" as const,
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: formatFailureMessage(ob.message, ob.counterexample),
    level: "static-ir-proved" as const,
    ...optCounterexample(ob.counterexample),
  }))
  const proved: ReceiptClaim[] = []
  const userModuleName = "PrismaProjectObligations"
  const [result] = await Promise.all([
    kernelObs.length > 0
      ? runFrameworkKernel("prisma/PrismaKernel", userModuleName, buildPrismaBatchModule(userModuleName, kernelObs), "prisma/prisma-kernel", opts)
      : Promise.resolve(undefined),
    ...raceObs.map((ob) => verifyRaceWithZ3(ob, opts, proved, findings)),
  ])
  if (result !== undefined) {
    kernelObs.forEach((ob, i) => recordMember(ob, findBayleafMember(result.members, methodNameFor(ob, i)), proved, findings))
  }
  return { ...(result !== undefined ? { result } : {}), findings, proved, coveredRuleIds }
}
