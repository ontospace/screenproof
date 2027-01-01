// Batches Prisma obligations into Bayleaf kernel proofs and Z3 QF_LIA race verification.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { runZ3Smt2 } from "../../verify/smt"
import { findBayleafMember, optZ3Fields, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { PrismaObligation, PrismaRuleId } from "./extract"
import { replayRace } from "./race-replay"
import { buildRaceQuery } from "./race-schedule"
import type { CatchRecoveryAction, PrismaRaceIr, TxIsolationLevel } from "./extract-helpers"
import { buildPrismaSourceMethod, recordPrismaSource } from "./source-proof"

export type PrismaComposeOptions = FrameworkComposeOptions

export interface PrismaKernelBatchResult {
  readonly result?: ComposeKernelResult
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
}
const methodNameFor = (i: number): string => `VerifyPrisma_${i}`

export const buildPrismaBatchModule = (moduleName: string, obligations: readonly PrismaObligation[]): string => {
  const methods = obligations.map((ob, i) => buildPrismaSourceMethod(methodNameFor(i), ob)).filter((s) => s !== undefined)
  return `module ${moduleName} {\n  import opened PrismaKernel\n\n${methods.join("\n\n")}\n}\n`
}

const ISO_LEVEL_CODE: Readonly<Record<TxIsolationLevel, number>> = {
  none: 0,
  ReadUncommitted: 1,
  default: 2,
  ReadCommitted: 2,
  RepeatableRead: 3,
  Serializable: 4,
  Snapshot: 5,
}

const CATCH_ACTION_CODE: Readonly<Record<CatchRecoveryAction, number>> = {
  none: 0,
  rethrow: 1,
  return: 2,
  "retry-read": 3,
  continue: 4,
}

const parsePrismaErrCode = (code: string | undefined): number => {
  if (code === undefined) return -1
  const m = /^P(\d+)$/.exec(code)
  return m?.[1] !== undefined ? Number(m[1]) : -1
}

const expandWhereKeys = (whereKeys: readonly string[], createSet: ReadonlySet<string>): readonly string[] => {
  const out: string[] = []
  for (const k of whereKeys) {
    if (createSet.has(k)) {
      out.push(k)
      continue
    }
    const parts = k.includes("_") ? k.split("_").filter((p) => p.length > 0) : []
    if (parts.length >= 2 && parts.every((p) => createSet.has(p))) out.push(...parts)
    else out.push(k)
  }
  return out
}

const buildKeyCompatSmt2 = (findWhereKeys: readonly string[], createDataKeys: readonly string[]): readonly string[] => {
  if (findWhereKeys.length === 0 || createDataKeys.length === 0) return ["(assert (= keysMatch 0))"]
  const createSet = new Set(createDataKeys)
  const whereExpanded = expandWhereKeys(findWhereKeys, createSet)
  const idMap = new Map<string, number>()
  const idOf = (k: string): number => {
    const existing = idMap.get(k)
    if (existing !== undefined) return existing
    const next = idMap.size
    idMap.set(k, next)
    return next
  }
  const createIds = [...new Set(createDataKeys.map((k) => idOf(k)))]
  const lines: string[] = []
  const matchVars: string[] = []
  whereExpanded.forEach((k, idx) => {
    const id = idOf(k)
    const wk = `wk_${idx}`
    const ok = `wkOk_${idx}`
    const eqTerms = createIds.map((cid) => `(= ${wk} ${cid})`)
    const inCreate = eqTerms.length === 1 ? eqTerms[0]! : `(or ${eqTerms.join(" ")})`
    lines.push(`(declare-const ${wk} Int)`, `(declare-const ${ok} Int)`, `(assert (= ${wk} ${id}))`, `(assert (= ${ok} (ite ${inCreate} 1 0)))`)
    matchVars.push(`(= ${ok} 1)`)
  })
  const allMatch = matchVars.length === 1 ? matchVars[0]! : `(and ${matchVars.join(" ")})`
  lines.push(`(assert (= keysMatch (ite ${allMatch} 1 0)))`)
  return lines
}

/** Lower an extracted Prisma find/create/tx/catch IR directly into a Z3 QF_LIA interleaving query. */
export const buildPrismaRaceSmt2 = (ir: PrismaRaceIr): string => {
  if (ir.plan !== undefined) return buildRaceQuery(ir.plan).concern
  const modelTag = ir.model.replace(/[^A-Za-z0-9_]/g, "_") || "model"
  const keysTag = ir.findWhereKeys.length > 0 ? ir.findWhereKeys.map((k) => k.replace(/[^A-Za-z0-9_]/g, "_")).join(",") : "none"
  const catchParamTag = (ir.catchInfo.catchParam ?? "none").replace(/[^A-Za-z0-9_]/g, "_")
  const isoCode = ISO_LEVEL_CODE[ir.txIsolation]
  const actionCode = CATCH_ACTION_CODE[ir.catchInfo.recoveryAction]
  const errCodeNum = parsePrismaErrCode(ir.catchInfo.comparedCode)
  const keyCompatLines = buildKeyCompatSmt2(ir.findWhereKeys, ir.createDataKeys)
  return [
    `; model=${modelTag} find=${ir.findMethod} where=[${keysTag}] catch=${catchParamTag}`,
    "(set-logic QF_LIA)",
    "(declare-const dbRows0 Int)",
    "(declare-const isUpsert Int)",
    "(declare-const inTx Int)",
    "(declare-const isoLevel Int)",
    "(declare-const findUsesTx Int)",
    "(declare-const createUsesTx Int)",
    "(declare-const guardChecksAbsent Int)",
    "(declare-const catchPresent Int)",
    "(declare-const catchChecksCodeEq Int)",
    "(declare-const catchErrCode Int)",
    "(declare-const catchAction Int)",
    "(declare-const catchFallsThrough Int)",
    "(declare-const keysMatch Int)",
    "(declare-const serializedByTx Int)",
    "(declare-const atomicOp Int)",
    "(declare-const catchHandlesP2002 Int)",
    "(declare-const w1Saw Int)",
    "(declare-const w1ExecCreate Int)",
    "(declare-const w1Creates Int)",
    "(declare-const w1UniqueErr Int)",
    "(declare-const dbAfterW1 Int)",
    "(declare-const w2Saw Int)",
    "(declare-const w2ExecCreate Int)",
    "(declare-const w2Creates Int)",
    "(declare-const w2UniqueErr Int)",
    "(declare-const dbFinal Int)",
    "(declare-const totalCreates Int)",
    "(declare-const w1UnhandledErr Int)",
    "(declare-const w2UnhandledErr Int)",
    `(assert (= isUpsert ${ir.isUpsert ? 1 : 0}))`,
    `(assert (= inTx ${ir.inTransaction ? 1 : 0}))`,
    `(assert (= isoLevel ${isoCode}))`,
    `(assert (= findUsesTx ${ir.findUsesTxClient ? 1 : 0}))`,
    `(assert (= createUsesTx ${ir.createUsesTxClient ? 1 : 0}))`,
    `(assert (= guardChecksAbsent ${ir.guardChecksAbsent ? 1 : 0}))`,
    `(assert (= catchPresent ${ir.catchInfo.present ? 1 : 0}))`,
    `(assert (= catchChecksCodeEq ${ir.catchInfo.checksCodeEq ? 1 : 0}))`,
    `(assert (= catchErrCode ${errCodeNum}))`,
    `(assert (= catchAction ${actionCode}))`,
    `(assert (= catchFallsThrough ${ir.catchInfo.fallsThroughToRethrow ? 1 : 0}))`,
    ...keyCompatLines,
    "(assert (or (= dbRows0 0) (= dbRows0 1)))",
    "(assert (= serializedByTx (ite (and (= inTx 1) (= isoLevel 4) (= findUsesTx 1) (= createUsesTx 1)) 1 0)))",
    "(assert (= atomicOp (ite (and (= keysMatch 1) (or (= isUpsert 1) (= serializedByTx 1))) 1 0)))",
    "(assert (= catchHandlesP2002 (ite (and (= keysMatch 1) (= catchPresent 1) (= catchChecksCodeEq 1) (= catchErrCode 2002) (>= catchAction 2) (= catchFallsThrough 0)) 1 0)))",
    "(assert (= w1Saw dbRows0))",
    "(assert (= w1ExecCreate (ite (or (= isUpsert 1) (= guardChecksAbsent 0) (= w1Saw 0)) 1 0)))",
    "(assert (= w1Creates (ite (and (= w1ExecCreate 1) (= dbRows0 0)) 1 0)))",
    "(assert (= w1UniqueErr (ite (and (= w1ExecCreate 1) (= isUpsert 0) (= dbRows0 1)) 1 0)))",
    "(assert (= dbAfterW1 (+ dbRows0 w1Creates)))",
    "(assert (= w2Saw (ite (= atomicOp 1) dbAfterW1 dbRows0)))",
    "(assert (= w2ExecCreate (ite (or (= isUpsert 1) (= guardChecksAbsent 0) (= w2Saw 0)) 1 0)))",
    "(assert (= w2Creates (ite (and (= w2ExecCreate 1) (= dbAfterW1 0)) 1 0)))",
    "(assert (= w2UniqueErr (ite (and (= w2ExecCreate 1) (= isUpsert 0) (= dbAfterW1 1)) 1 0)))",
    "(assert (= dbFinal (+ dbAfterW1 w2Creates)))",
    "(assert (= totalCreates (+ w1Creates w2Creates)))",
    "(assert (= w1UnhandledErr (ite (and (= w1UniqueErr 1) (= catchHandlesP2002 0)) 1 0)))",
    "(assert (= w2UnhandledErr (ite (and (= w2UniqueErr 1) (= catchHandlesP2002 0)) 1 0)))",
    "(assert (or (> dbFinal 1) (> totalCreates 1) (= w1UnhandledErr 1) (= w2UnhandledErr 1)))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
}

const verifyRaceWithZ3 = async (ob: PrismaObligation, opts: PrismaComposeOptions, proved: ReceiptClaim[], findings: ReceiptFinding[]): Promise<void> => {
  const location = `${ob.file}:${ob.line}`
  const inconclusive = (reason: string): void => {
    findings.push({
      severity: "inconclusive",
      code: ob.ruleId,
      location,
      message: `Prisma concurrency check on "${ob.subject}" is inconclusive: ${reason}.`,
      level: "unverified",
    })
  }
  const plan = ob.raceIr?.plan
  if (plan === undefined) return inconclusive("missing source workflow")
  if (plan.success.length + plan.conflict.length === 0) return inconclusive("no complete workflow paths")
  const query = buildRaceQuery(plan)
  const flags = { logic: "QF_LIA" as const, ruleId: ob.ruleId, ...optZ3Fields(opts) }
  const res = await runZ3Smt2(query.concern, flags)
  if (res.status === "sat") {
    const replay = replayRace(plan, query, parseSmtIntModel(res.model))
    if (replay === undefined) return inconclusive("the Z3 witness could not be replayed")
    findings.push({
      severity: "error",
      code: ob.ruleId,
      location,
      message: `Concurrent operations on "${ob.subject}" can create duplicate records or fail to recover from P2002.`,
      level: "smt-proved",
      counterexample: `Solver witness (interleaved findUnique+create): ${replay}`,
    })
    return
  }
  if (res.status !== "unsat") return inconclusive(`Z3 returned ${res.status}${res.reason !== undefined ? ` (${res.reason})` : ""}`)
  const reasons = query.paths.flatMap(({ path }) => (path.unmodeled !== undefined ? [path.unmodeled] : []))
  if (reasons.length > 0) {
    const unknown = await runZ3Smt2(query.unknown, flags)
    if (unknown.status !== "unsat") return inconclusive(`possible unsupported workflow path: ${[...new Set(reasons)].join(", ")}`)
  }
  const reachable = await runZ3Smt2(query.reach, flags)
  if (reachable.status !== "sat") return inconclusive(`no reachable create was established (${reachable.status})`)
  const scope = plan.assumedUniqueKeys ? "uniqueness from modeled findUnique keys" : "loaded schema unique keys"
  const detail = `Two-worker interleaving model for "${ob.subject}" with at most one initially present row and ${scope}. Z3 QF_LIA returned unsat (${res.receipt?.queryDigest.slice(0, 12) ?? res.solverVersionTag}).`
  proved.push({
    ruleId: ob.ruleId,
    file: ob.file,
    line: ob.line,
    subject: ob.subject,
    property: "Concurrent operations preserve modeled uniqueness and recover the conflicting row on P2002.",
    level: "smt-proved",
    detail,
  })
}

const runSourceBatch = async (
  rule: PrismaRuleId,
  obs: readonly PrismaObligation[],
  opts: PrismaComposeOptions,
  proved: ReceiptClaim[],
  findings: ReceiptFinding[]
): Promise<ComposeKernelResult | undefined> => {
  const moduleName = "PrismaProjectObligations"
  const run = obs.some((ob) => buildPrismaSourceMethod("Probe", ob) !== undefined)
  const result = run ? await runFrameworkKernel("prisma/PrismaKernel", moduleName, buildPrismaBatchModule(moduleName, obs), rule, opts) : undefined
  for (let i = 0; i < obs.length; i += 1) {
    const member = result !== undefined ? findBayleafMember(result.members, methodNameFor(i), moduleName) : undefined
    await recordPrismaSource(obs[i]!, member, opts, proved, findings)
  }
  return result
}

export const verifyPrismaObligationsWithBayleaf = async (obligations: readonly PrismaObligation[], opts: PrismaComposeOptions = {}): Promise<PrismaKernelBatchResult> => {
  const coveredRuleIds = new Set<string>(obligations.map((ob) => ob.ruleId))
  const proved: ReceiptClaim[] = []
  const findings: ReceiptFinding[] = []
  const source = (["prisma/tx-client-escape", "prisma/tenant-scope-missing", "prisma/sensitive-field-leak"] as const).map((rule) =>
    runSourceBatch(
      rule,
      obligations.filter((ob) => ob.ruleId === rule),
      opts,
      proved,
      findings
    )
  )
  const [tx, tenant, projection] = await Promise.all([
    ...source,
    ...obligations.filter((ob) => ob.ruleId === "prisma/find-then-create-race").map((ob) => verifyRaceWithZ3(ob, opts, proved, findings)),
  ])
  const result = tx ?? tenant ?? projection
  return { ...(result !== undefined ? { result } : {}), findings, proved, coveredRuleIds }
}
