import { computeDigest, mintEngineReceipt, type EngineReceipt, type ProofLevel } from "../../../receipt"
import type { SourceBatch } from "../../../standard/define"
import { decideKernel } from "../../../verify/kernel-decision"
import { runZ3Smt2, type SmtRunOptions } from "../../../verify/smt"
import type { Result, SymbolicObservation } from "./model"
import { and, decodeWitness, replayInputs, inputConstraints, inputDeclarations, not, type Bool } from "./numeric"

export type Decision =
  | { readonly status: "holds" | "violated"; readonly level: ProofLevel; readonly evidence: Readonly<Record<string, unknown>>; readonly receipt: EngineReceipt }
  | { readonly status: "inconclusive"; readonly reason: string }
  | { readonly status: "unreachable" }

const smtOptions = (ctx: SourceBatch, row: Result): SmtRunOptions => {
  const { opts } = ctx
  const integer = [...row.reach.inputs.values(), ...(row.kind === "symbolic" ? row.condition.inputs.values() : [])].some((arg) => arg.sort === "integer")
  return {
    logic: integer ? "ALL" : "QF_FPBV",
    ruleId: row.rule,
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache === undefined ? {} : { cache: opts.cache }),
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
  }
}
const smtQuery = (row: Result, path: Bool, property?: Bool): string => {
  const expression = property === undefined ? path : and(path, property)
  const location = `${row.site.file}:${row.site.line}:${row.site.column}:${String(row.evidence.sourceDigest ?? "")}`
  const vars = [...expression.inputs.keys()]
  return [
    `; source ${computeDigest(location)}`,
    `(set-logic ${[...expression.inputs.values()].some((arg) => arg.sort === "integer") ? "ALL" : "QF_FPBV"})`,
    ...inputDeclarations(expression),
    ...inputConstraints(expression),
    ...(path.literal === true ? [] : [`(assert ${path.smt})`]),
    ...(property === undefined ? [] : [`(assert ${property.smt})`]),
    "(check-sat)",
    ...(vars.length === 0 ? [] : ["(get-model)"]),
  ].join("\n")
}
const undecided = (reason: string): Decision => ({ status: "inconclusive", reason })
const pathStatus = async (ctx: SourceBatch, row: Result): Promise<"reachable" | "unreachable" | string> => {
  if (row.reach.literal !== undefined) return row.reach.literal ? "reachable" : "unreachable"
  const query = smtQuery(row, row.reach)
  const status = await runZ3Smt2(query, { ...smtOptions(ctx, row), skipVacuityCheck: true })
  return status.status === "sat" ? "reachable" : status.status === "unsat" ? "unreachable" : (status.reason ?? `Path feasibility returned ${status.status}.`)
}

const symbolic = async (ctx: SourceBatch, row: SymbolicObservation): Promise<Decision> => {
  const violation = not(row.condition)
  if (violation.literal === false) return undecided("The binary64 obligation simplified to a closed value without a corresponding ground kernel projection.")
  const formula = and(row.reach, violation)
  const constraint = smtQuery(row, row.reach, violation)
  const proof = await runZ3Smt2(constraint, smtOptions(ctx, row))
  if (proof.receipt === undefined) return undecided(proof.reason ?? `The binary64 solver returned ${proof.status} without a receipt.`)
  const evidence = { ...row.evidence, engine: "z3", constraint, path: row.reach.smt }
  if (proof.status === "unsat") return { status: "holds", level: "smt-proved", evidence, receipt: proof.receipt }
  if (proof.status !== "sat") return undecided(proof.reason ?? "The binary64 solver did not decide the violation condition.")
  const model = decodeWitness(proof.model, formula)
  if (model === undefined || !row.reach.eval(model) || row.condition.eval(model))
    return undecided("The binary64 countermodel could not be replayed against the lowered path and property.")
  const inputs = replayInputs(formula, model)
  const witness = inputs === undefined ? undefined : await row.replay(model)
  if (witness === undefined) return undecided("The binary64 countermodel did not reproduce a violation in the runtime projection.")
  return { status: "violated", level: "smt-proved", evidence: { ...evidence, inputs, witness }, receipt: proof.receipt }
}

export const decide = async (ctx: SourceBatch, row: Result): Promise<Decision> => {
  const { opts } = ctx
  if (opts.signal?.aborted) return undecided("JavaScript runtime verification was cancelled.")
  if (opts.skipProve) return undecided("JavaScript runtime verification was disabled.")
  if (opts.skipSmt && (row.kind !== "bounded" || row.reach.literal === undefined)) return undecided("The solver needed for this JavaScript obligation was disabled.")
  const path = await pathStatus(ctx, row)
  if (path === "unreachable") return { status: "unreachable" }
  if (path !== "reachable") return undecided(path)
  if (row.kind === "symbolic") return symbolic(ctx, row)
  if (row.kind === "bounded") {
    const witness = row.status === "violated" ? await row.replay() : undefined
    if (row.status === "violated" && witness === undefined) return undecided("The regular-pattern automaton finding did not replay.")
    const evidence = { ...row.evidence, engine: "model-checker", ...(witness === undefined ? {} : { witness }) }
    const queryDigest = computeDigest(JSON.stringify([row.rule, row.site, row.property, evidence]))
    return {
      status: row.status,
      level: "bounded-model-checked",
      evidence,
      receipt: mintEngineReceipt({ engine: "model-checker", ruleId: row.rule, queryDigest, assertionCount: 1, status: row.status === "violated" ? "sat" : "checked" }),
    }
  }
  const result = await decideKernel({
    kernelId: "web/JsRuntimeSemanticsKernel",
    ruleId: row.rule,
    proposition: row.proposition,
    source: `${row.site.file}:${row.site.line}:${row.site.column}:${String(row.evidence.sourceDigest ?? "")}`,
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache === undefined ? {} : { cache: opts.cache }),
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
    ...(opts.bayleafBackend === undefined ? {} : { backend: opts.bayleafBackend }),
  })
  if (result.status === "inconclusive") return undecided(result.reason)
  const witness = result.status === "violated" ? await row.replay() : undefined
  if (result.status === "violated" && witness === undefined) return undecided("The kernel complement was proved, but a source-level replay of the counterexample was unavailable.")
  const evidence = { ...row.evidence, engine: "bayleaf", constraint: row.proposition, path: row.reach.smt, ...(witness === undefined ? {} : { witness }) }
  return { status: result.status, level: "smt-proved", evidence, receipt: result.receipt }
}
