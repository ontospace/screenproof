// Z3 QF_LIA encoder and fail-closed verifier for extracted DB TOCTOU facts.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import { runZ3Smt2 } from "../../verify/smt"
import { formatFailureMessage, optCounterexample, optZ3Fields, type FrameworkComposeOptions } from "../compose-helpers"
import type { DbObligation, ToctouFacts } from "./extract"
import { replaySpend } from "./toctou-execution"
import { buildSpendQuery } from "./toctou-schedule"

const SQL_PLACEHOLDER_RE = /^(?:\$\d+|\?|:[A-Za-z_]\w*)$/
const intLitOrUndef = (v: number | undefined): number | undefined => (v !== undefined && Number.isInteger(v) ? v : undefined)
const isSqlKey = (k: string | undefined): boolean => k !== undefined && k.startsWith("sql:")
const sameParam = (ak: string | undefined, an: string | undefined, bk: string | undefined, bn: string | undefined): boolean =>
  ak !== undefined && bk !== undefined ? ak === bk : an !== undefined && bn !== undefined && an === bn

const amtConstraintLines = (facts: ToctouFacts): readonly string[] => {
  const opLit = facts.writeOperand?.kind === "literal" ? intLitOrUndef(facts.writeOperand.value) : undefined
  if (opLit !== undefined && opLit >= 0) return [`(assert (= amtA ${opLit}))`, `(assert (= amtB ${opLit}))`]
  return ["(assert (> amtA 0))", "(assert (> amtB 0))"]
}

const whereGuardLines = (facts: ToctouFacts): { readonly hasWhere: number; readonly lines: readonly string[] } => {
  const g = facts.whereGuard
  if (g === undefined) return { hasWhere: 0, lines: ["(assert (= passWhereA 1))", "(assert (= passWhereB 1))"] }
  const cmpOp = g.op === ">" ? ">" : ">="
  if (g.rhsKind === "literal") {
    const lit = intLitOrUndef(g.rhsValue) ?? 0
    return {
      hasWhere: 1,
      lines: [
        `(assert (= guardRhsA ${lit}))`,
        `(assert (= guardRhsB ${lit}))`,
        `(assert (= passWhereA (ite (${cmpOp} b0 guardRhsA) 1 0)))`,
        `(assert (= passWhereB (ite (${cmpOp} bAfterA guardRhsB) 1 0)))`,
      ],
    }
  }
  const matchesWrite = facts.writeOperand?.kind === "param" && sameParam(g.rhsKey, g.rhsName, facts.writeOperand.key, facts.writeOperand.name)
  const rhsBind = matchesWrite ? ["(assert (= guardRhsA amtA))", "(assert (= guardRhsB amtB))"] : ["(assert (>= guardRhsA 0))", "(assert (>= guardRhsB 0))"]
  return {
    hasWhere: 1,
    lines: [...rhsBind, `(assert (= passWhereA (ite (${cmpOp} b0 guardRhsA) 1 0)))`, `(assert (= passWhereB (ite (${cmpOp} bAfterA guardRhsB) 1 0)))`],
  }
}

const checkRhsLines = (facts: ToctouFacts): readonly string[] => {
  const c = facts.checkRhs
  const w = facts.writeOperand
  if (c?.kind === "literal") {
    const lit = intLitOrUndef(c.value) ?? 0
    return [`(assert (= checkRhsA ${lit}))`, `(assert (= checkRhsB ${lit}))`]
  }
  if (
    c?.kind === "param" &&
    w?.kind === "param" &&
    sameParam(c.key, c.name, w.key, w.name) &&
    !isSqlKey(c.key) &&
    !isSqlKey(w.key) &&
    !SQL_PLACEHOLDER_RE.test(w.name ?? "") &&
    !SQL_PLACEHOLDER_RE.test(c.name ?? "")
  ) {
    return ["(assert (= checkRhsA amtA))", "(assert (= checkRhsB amtB))"]
  }
  if (c === undefined && w !== undefined) return ["(assert (= checkRhsA amtA))", "(assert (= checkRhsB amtB))"]
  return ["(assert (>= checkRhsA 0))", "(assert (>= checkRhsB 0))"]
}

const checkPassExpr = (lhs: string, rhs: string, op: ToctouFacts["checkOp"], negated: boolean | undefined): string => {
  if (op === undefined) return "true"
  const neg = negated ?? true
  if (op === "<") return neg ? `(>= ${lhs} ${rhs})` : `(< ${lhs} ${rhs})`
  if (op === "<=") return neg ? `(> ${lhs} ${rhs})` : `(<= ${lhs} ${rhs})`
  if (op === ">") return neg ? `(<= ${lhs} ${rhs})` : `(> ${lhs} ${rhs})`
  if (op === ">=") return neg ? `(< ${lhs} ${rhs})` : `(>= ${lhs} ${rhs})`
  const eq = `(= ${lhs} ${rhs})`
  if (op === "===" || op === "==") return neg ? `(not ${eq})` : eq
  return neg ? eq : `(not ${eq})`
}

/** Lower extracted `ToctouFacts` (read/check/write/WHERE/lock/isolation/version) directly into Z3 QF_LIA. */
export const buildToctouSmt2 = (facts: ToctouFacts): string => {
  if (facts.relation !== undefined) return buildSpendQuery(facts.relation).violation
  const tag = facts.readField.replace(/[^A-Za-z0-9_]/g, "_") || "field"
  const wg = whereGuardLines(facts)
  const writeOp = facts.writeOp ?? "sub"
  const isAdd = writeOp === "add"
  const header = [`; field=${tag} writeOp=${writeOp} where=${wg.hasWhere}`, "(set-logic QF_LIA)"]
  if (isAdd) {
    const limitLit = facts.checkRhs?.kind === "literal" ? intLitOrUndef(facts.checkRhs.value) : undefined
    const limitLines = limitLit !== undefined ? [`(assert (= limitVal ${limitLit}))`] : ["(assert (>= limitVal 0))"]
    const passA = checkPassExpr("rA", "limitVal", facts.checkOp, facts.checkNegated)
    const passB = checkPassExpr("rB", "limitVal", facts.checkOp, facts.checkNegated)
    const decls = ["b0", "amtA", "amtB", "limitVal", "hasRowLock", "hasSerializableTx", "hasVersionCas", "serialized", "rA", "rB", "passAppA", "passAppB", "bAfterA", "bFinal"]
    return [
      ...header,
      ...decls.map((v) => `(declare-const ${v} Int)`),
      "(assert (>= b0 0))",
      ...amtConstraintLines(facts),
      ...limitLines,
      "(assert (<= b0 limitVal))",
      `(assert (= hasRowLock ${facts.hasRowLockSqlLiteral ? 1 : 0}))`,
      `(assert (= hasSerializableTx ${facts.hasSerializableTx ? 1 : 0}))`,
      `(assert (= hasVersionCas ${facts.hasOptimisticVersionWhere ? 1 : 0}))`,
      "(assert (= serialized (ite (or (= hasRowLock 1) (= hasSerializableTx 1) (= hasVersionCas 1)) 1 0)))",
      "(assert (= rA b0))",
      `(assert (= passAppA (ite ${passA} 1 0)))`,
      "(assert (= bAfterA (ite (= passAppA 1) (+ b0 amtA) b0)))",
      "(assert (= rB (ite (= serialized 1) bAfterA b0)))",
      `(assert (= passAppB (ite (and (= passAppA 1) (= hasVersionCas 1) (= serialized 1)) 0 (ite ${passB} 1 0))))`,
      "(assert (= bFinal (ite (= passAppB 1) (+ bAfterA amtB) bAfterA)))",
      "(assert (> bFinal limitVal))",
      "(check-sat)",
      "(get-model)",
    ].join("\n")
  }
  const decls = [
    "b0",
    "amtA",
    "amtB",
    "checkRhsA",
    "checkRhsB",
    "guardRhsA",
    "guardRhsB",
    "hasRowLock",
    "hasSerializableTx",
    "hasVersionCas",
    "serialized",
    "rA",
    "rB",
    "passAppA",
    "passAppB",
    "passWhereA",
    "passWhereB",
    "casOkB",
    "bAfterA",
    "bFinal",
  ]
  return [
    ...header,
    ...decls.map((v) => `(declare-const ${v} Int)`),
    "(assert (>= b0 0))",
    ...amtConstraintLines(facts),
    ...checkRhsLines(facts),
    `(assert (= hasRowLock ${facts.hasRowLockSqlLiteral ? 1 : 0}))`,
    `(assert (= hasSerializableTx ${facts.hasSerializableTx ? 1 : 0}))`,
    `(assert (= hasVersionCas ${facts.hasOptimisticVersionWhere ? 1 : 0}))`,
    "(assert (= serialized (ite (or (= hasRowLock 1) (= hasSerializableTx 1) (= hasVersionCas 1)) 1 0)))",
    "(assert (= rA b0))",
    `(assert (= passAppA (ite ${checkPassExpr("rA", "checkRhsA", facts.checkOp, facts.checkNegated)} 1 0)))`,
    "(assert (= bAfterA (ite (and (= passAppA 1) (= passWhereA 1)) (- b0 amtA) b0)))",
    "(assert (= rB (ite (= serialized 1) bAfterA b0)))",
    `(assert (= passAppB (ite ${checkPassExpr("rB", "checkRhsB", facts.checkOp, facts.checkNegated)} 1 0)))`,
    "(assert (= casOkB (ite (and (= hasVersionCas 1) (not (= bAfterA b0))) 0 1)))",
    ...wg.lines,
    "(assert (= bFinal (ite (and (= passAppB 1) (= passWhereB 1) (= casOkB 1)) (- bAfterA amtB) bAfterA)))",
    "(assert (< bFinal 0))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
}

/** Verify the actual read/check/write model. The solver selects schedule ranks
 * and row values; the concrete executor validates the selected witness. */
export const verifyToctouWithZ3 = async (ob: DbObligation, opts: FrameworkComposeOptions, proved: ReceiptClaim[], findings: ReceiptFinding[]): Promise<void> => {
  const location = `${ob.file}:${ob.line}`
  const inconclusive = (reason: string): void => {
    findings.push({ severity: "inconclusive", code: ob.ruleId, location, message: `TOCTOU check on "${ob.subject}" is inconclusive: ${reason}.`, level: "unverified" })
  }
  if (ob.unmodeled !== undefined && ob.unmodeled.length > 0) return inconclusive(ob.unmodeled.join(", "))
  const relation = ob.toctouFacts?.relation
  if (relation === undefined) return inconclusive("no relational SQL/ORM model for this write")
  const query = buildSpendQuery(relation)
  const flags = { logic: "QF_LIA" as const, ruleId: ob.ruleId, ...optZ3Fields(opts) }
  const res = await runZ3Smt2(query.violation, flags)
  if (res.status === "sat") {
    const replay = replaySpend(relation, query.fields, parseSmtIntModel(res.model))
    if (replay === undefined) return inconclusive("the Z3 schedule could not be replayed")
    const witness = `Solver witness (${relation.serializable ? "Serializable" : "Read Committed"} interleaving): ${replay}`
    findings.push({
      severity: "error",
      code: ob.ruleId,
      location,
      message: formatFailureMessage(`Concurrent writes can violate the quantity bound on "${ob.subject}".`, witness),
      level: "smt-proved",
      ...optCounterexample(witness),
    })
    return
  }
  if (res.status === "unsat") {
    const reachable = await runZ3Smt2(query.reachability, flags)
    if (reachable.status !== "sat") return inconclusive(`a reachable write was not established (${reachable.status})`)
    const isolation = relation.serializable ? "serializable" : relation.lockRead ? "Read Committed with row locks" : "Read Committed"
    const aux = query.fields.auxiliary.size > 0 ? "; at most two rows per auxiliary relation" : ""
    const detail = `Two sessions at ${isolation}, three rows with distinct IDs, ${relation.singleResult ? "a unique read predicate, " : ""}non-null resource values and exact integer arithmetic${aux}. Z3 QF_LIA returned unsat for a violating schedule (${res.receipt?.queryDigest.slice(0, 12) ?? res.solverVersionTag}).`
    proved.push({
      ruleId: ob.ruleId,
      file: ob.file,
      line: ob.line,
      subject: ob.subject,
      property: `Concurrent writes preserve the modeled quantity bound on "${ob.subject}".`,
      level: "smt-proved",
      detail,
    })
    return
  }
  inconclusive(`Z3 returned ${res.status}${res.reason !== undefined ? ` (${res.reason})` : ""}`)
}
