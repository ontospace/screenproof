// Float64 contracts over the typed TypeScript IR. Text equality adds UTF-16 sequences to the Z3 query.
import { computeDigest } from "../../receipt"
import type { VcCache } from "../cache"
import { readFloatBindings } from "../float-bindings"
import { runZ3Smt2, type SmtRunResult } from "../smt"
import { orderEnclosure } from "./fp-order-enclosure"
import type { FpObligation } from "./fp-induction"
import { FpProgram, FpProgramLimit } from "./fp-program"
import type { FpBool } from "./fp-terms"
import { floatModel, pinInputs, sampleFloatBindings, witnessReplay, type FpWitness } from "./fp-witness"
import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness"
import type { ContractFinding, IrExpr, IrFunction, IrModule, IrStmt } from "./types"

export type FpProbeVerdict = "proved" | "refuted" | "inconclusive"
export interface FpProbeOutcome {
  readonly functionName: string
  readonly filePath: string
  readonly line: number
  readonly verdict: FpProbeVerdict
  readonly failureKind?: FpWitness["failure"]["kind"]
  readonly counterexample?: string
  readonly reason?: string
  readonly finding?: ContractFinding
  readonly queryDigest?: string
  readonly assertionCount?: number
}
export interface FpProbeOptions {
  readonly seed?: number
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly timeoutMs?: number
  readonly module?: IrModule
  readonly isolateAssertions?: boolean
}
interface QueryEvidence {
  readonly script: string
  readonly result: SmtRunResult
}

const subject = (fn: IrFunction) => ({ functionName: fn.name, filePath: fn.filePath, line: fn.line })

const inconclusive = (fn: IrFunction, reason: string): FpProbeOutcome => ({
  ...subject(fn),
  verdict: "inconclusive",
  reason,
  finding: {
    ...subject(fn),
    ruleId: "ts/contract-error",
    severity: "inconclusive",
    message: `Cannot soundly verify "${fn.name}" under IEEE-754 Float64 semantics: ${reason}`,
    column: 1,
  },
})

const refuted = (fn: IrFunction, witness: FpWitness, solverModel: boolean): FpProbeOutcome => {
  const { bindingText, failure } = witness
  const line = failure.clause?.line ?? fn.line
  const column = failure.clause?.column ?? 1
  const index = failure.kind === "postcondition" ? failure.index : undefined
  const ensures = index === undefined ? undefined : fn.ensuresText?.[index]
  const property =
    failure.kind === "recursive-progress"
      ? `decreases clause in ${failure.callee}`
      : failure.kind === "cycle" || failure.kind === "progress"
        ? "loop progress"
        : failure.kind === "invariant"
          ? `loop invariant ${failure.clause?.expr ?? ""}`.trim() +
            (failure.iteration === undefined
              ? ""
              : failure.iteration === 0
                ? " on loop entry"
                : " after " + failure.iteration + (failure.iteration === 1 ? " loop iteration" : " loop iterations"))
          : failure.kind === "assertion"
            ? "source assertion"
            : failure.kind === "precondition"
              ? `precondition of ${failure.callee ?? "called function"}${failure.requirement === undefined ? "" : ` (${failure.requirement})`}`
              : failure.kind === "definedness"
                ? (failure.detail ?? "access through a nullish value")
                : ensures === undefined
                  ? "postcondition"
                  : `ensures ${ensures}`
  const message = `Contract violated in ${fn.name} under IEEE-754 Float64 semantics: ${property}${bindingText ? ` (${bindingText})` : ""}`
  return {
    ...subject(fn),
    verdict: "refuted",
    failureKind: failure.kind,
    counterexample: bindingText,
    reason: message,
    finding: {
      ...subject(fn),
      line,
      column,
      ruleId: "ts/contract-violation",
      severity: "error",
      message,
      level: solverModel && failure.kind !== "recursive-progress" ? "smt-proved" : "property-checked",
      counterexample: bindingText,
    },
  }
}

const expensive = (expr: IrExpr): boolean =>
  (expr.kind === "binop" && (expr.op === "/" || expr.op === "*" || expr.op === "+" || expr.op === "-")) ||
  (expr.kind === "call" && expr.name === "MathSqrt") ||
  childrenOf(expr).some(expensive)

const hasBodyContract = (statements: readonly IrStmt[]): boolean =>
  statements.some((stmt) => {
    if (stmt.kind === "assert") return true
    if (stmt.kind === "block") return hasBodyContract(stmt.stmts)
    if (stmt.kind === "if") return hasBodyContract(stmt.thenBranch) || hasBodyContract(stmt.elseBranch ?? [])
    if (stmt.kind === "while") return (stmt.invariantClauses?.length ?? 0) > 0 || stmt.decreases.length > 0 || hasBodyContract(stmt.body)
    return false
  })

const errorReason = (result: SmtRunResult, next: string): string => `${next} ${result.reason ?? `returned ${result.status}`}`

const limitsOf = (opts: FpProbeOptions) => {
  const end = Date.now() + (opts.timeoutMs ?? 5_000)
  return {
    remaining: () => end - Date.now(),
    stop: () => opts.signal?.aborted === true || Date.now() >= end,
    reason: () => (opts.signal?.aborted ? "Z3 proof aborted by caller signal." : "Z3 Float64 proof deadline exceeded."),
  }
}

const makeQuery =
  (opts: FpProbeOptions, limits: ReturnType<typeof limitsOf>) =>
  async (program: FpProgram, assertions: readonly FpBool[], model = true, budget?: number, enclose = false): Promise<QueryEvidence> => {
    const original = program.terms.script(assertions, model, enclose)
    const order = enclose && program.terms.enclosures.grid.hasSplit ? orderEnclosure(original, program.terms.enclosures.grid) : undefined
    const script = order ?? original
    const timeoutMs = Math.min(budget ?? Number.POSITIVE_INFINITY, limits.remaining())
    if (limits.stop()) throw new FpProgramLimit(limits.reason())
    const result = await runZ3Smt2(script, {
      seed: opts.seed ?? 0,
      logic: order ? "QF_UFLIA" : program.terms.logic,
      ruleId: "ts-dafny/fp-probe",
      skipVacuityCheck: true,
      timeoutMs,
      ...(opts.z3Path === undefined ? {} : { z3Path: opts.z3Path }),
      ...(opts.cache === undefined ? {} : { cache: opts.cache }),
      ...(opts.signal === undefined ? {} : { signal: opts.signal }),
    })
    if (limits.stop()) throw new FpProgramLimit(limits.reason())
    return { script, result }
  }
type Query = ReturnType<typeof makeQuery>

const candidateSettings = async (
  program: FpProgram,
  query: Query,
  limits: ReturnType<typeof limitsOf>
): Promise<{ readonly assumptions: readonly FpBool[]; readonly evidence?: QueryEvidence }> => {
  const { terms, candidates } = program
  const active = new Set(candidates)
  const settings = () => candidates.map((candidate) => (active.has(candidate) ? candidate.enabled : terms.not(candidate.enabled)))
  if (active.size === 0) return { assumptions: settings() }
  const failures = candidates.map((candidate) => {
    const flag = terms.placeholder("bool", "fpd")
    const violation = terms.or(...candidate.failures)
    return { candidate, flag, equality: terms.bool(`(= ${flag.text} ${violation.text})`) }
  })
  while (active.size > 0) {
    const enabled = failures.filter((failure) => active.has(failure.candidate))
    const evidence = await query(
      program,
      [...settings(), ...enabled.map((f) => f.equality), terms.or(...enabled.map((f) => f.flag))],
      true,
      Math.max(20, Math.floor(limits.remaining() / 4))
    )
    if (evidence.result.status === "unsat") return { assumptions: settings(), evidence }
    if (evidence.result.status !== "sat") break
    const values = readFloatBindings(evidence.result.model ?? "", "fpd_")
    const removed = enabled.filter((f) => values.get(f.flag.text.slice(4)) === true)
    if (removed.length === 0) break
    for (const item of removed) active.delete(item.candidate)
  }
  // Optional facts without an induction proof do not constrain the program.
  active.clear()
  return { assumptions: settings() }
}

const obligationQuery = (
  program: FpProgram,
  obligations: readonly FpObligation[],
  assumptions: readonly FpBool[],
  query: Query,
  isolated?: QueryEvidence[],
  tryEnclose = false
) => {
  const { terms } = program
  if (isolated && obligations.length) {
    let failed: FpObligation | undefined
    const solve = async (): Promise<QueryEvidence> => {
      // Every check retains its complete path condition and all proved
      // inductive facts. Commit each discharged VC to the final receipt.
      for (const [i, obligation] of obligations.entries()) {
        const fast = tryEnclose && terms.enclosures.bounds.size > 0 ? await query(program, [...assumptions, obligation.violation], false, 2000, true) : undefined
        const proof = fast?.result.status === "unsat" ? fast : await query(program, [...assumptions, obligation.violation])
        if (proof.result.status === "sat") failed = obligation
        if (proof.result.status !== "unsat" || i === obligations.length - 1) return proof
        isolated.push(proof)
      }
      throw new FpProgramLimit("missing isolated verification condition")
    }
    return { solve, failed: () => (failed ? [failed] : []) }
  }
  const flags = obligations.map((obligation) => {
    const flag = terms.placeholder("bool", "fpo")
    return { obligation, flag, equation: terms.bool(`(= ${flag.text} ${obligation.violation.text})`) }
  })
  const solve = async () => {
    // A large set of label equalities can force the solver to bit-blast
    // irrelevant alternatives. Discharge the same disjunction directly.
    // Keep the labeled run for SAT so replay can identify the failing VC.
    if (flags.length > 8) {
      const result = await query(program, [...assumptions, terms.or(...obligations.map((o) => o.violation))], false)
      if (result.result.status !== "sat") return result
    }
    return query(program, [...assumptions, ...flags.map((f) => f.equation), terms.or(...flags.map((f) => f.flag))])
  }
  const failed = (model: string | undefined): readonly FpObligation[] => {
    const values = readFloatBindings(model ?? "", "fpo_")
    return flags.filter((f) => values.get(f.flag.text.slice(4)) === true).map((f) => f.obligation)
  }
  return { solve, failed }
}

const matchesObligation = (fn: IrFunction, witness: FpWitness, obligations: readonly FpObligation[]): boolean => {
  const { failure } = witness
  return obligations.some((obligation) => {
    if (failure.kind === "postcondition" && obligation.kind === "postcondition") {
      const clause = failure.index === undefined ? undefined : fn.ensuresText?.[failure.index]
      return obligation.detail === (clause ?? "modeled result type")
    }
    if (failure.kind === "invariant" && obligation.kind === "invariant") return failure.clause?.pos === obligation.clause?.pos
    if (failure.kind === "precondition" && obligation.kind === "requires") return obligation.detail === `precondition of ${failure.callee}`
    return (failure.kind === "assertion" && obligation.kind === "assertion") || (failure.kind === "definedness" && obligation.kind === "definedness")
  })
}

const getModule = (fn: IrFunction, opts: FpProbeOptions): IrModule =>
  opts.module ?? { name: fn.name, filePath: fn.filePath, types: [], consts: [], functions: [fn], trustNotes: [], findings: [], options: {}, hasMixedIo: false, preludeHelpers: [] }

const verifyFloat64 = async (fn: IrFunction, mod: IrModule, opts: FpProbeOptions): Promise<FpProbeOutcome> => {
  const limits = limitsOf(opts)
  if (limits.stop()) return inconclusive(fn, limits.reason())
  const query = makeQuery(opts, limits)
  const root = mod.sourceFunctions?.get(fn.dafnyName) ?? fn
  if (root.unresolvedCallParameters && !root.inertDefaultBindings) return inconclusive(fn, "default or rest parameters need a JavaScript parameter binding model.")
  if (root.ensures.length === 0 && !hasBodyContract(root.body)) return inconclusive(fn, "no result, assertion, or loop contract was supplied.")
  const program = new FpProgram(root, mod)
  const evidence: QueryEvidence[] = []

  // A concrete, independently replayed violation can avoid an expensive
  // floating-point query. All proofs and normal refutations use the engine.
  if (
    (program.loops.length === 0 || program.terms.enclosures.grid.hasSplit || [...program.inputs.slots.values()].some(({ term }) => term.kind === "utf16")) &&
    ((program.inlinedCalls > 0 && program.terms.enclosures.bounds.size !== 0) ||
      [...program.root.requires, ...program.root.ensures, ...collectExprsFromStmts(program.root.body)].some(expensive))
  ) {
    const speculative = witnessReplay(program, mod)
    const candidate = sampleFloatBindings(
      program,
      (values) => {
        const witness = speculative.witness(values)
        return witness ? { witness, values: new Map(values) } : undefined
      },
      undefined,
      program.terms.enclosures.grid.hasSplit ? 128 : 2048,
      limits.stop
    )
    if (candidate && !limits.stop()) {
      // Constrain the exact formula to the sampled input. The model must
      // independently replay the corresponding failing source obligation.
      // A free induction head does not certify reachability. For a loop,
      // ask for a concrete prefix and replay its failing obligation.
      let exact = program
      if (program.loops.length) {
        try {
          const steps = candidate.witness.failure.iteration ?? 4
          exact = new FpProgram(root, mod, Math.min(steps + 1, 12))
        } catch (error) {
          if (error instanceof FpProgramLimit) return refuted(fn, candidate.witness, false)
          throw error
        }
      }
      const violations = exact.obligations.filter((o) => matchesObligation(fn, candidate.witness, [o]))
      if (violations.length && limits.remaining() > 100) {
        const pins = pinInputs(program, exact, candidate.values)
        const constraints = [exact.precondition, ...pins, exact.terms.or(...violations.map((o) => o.violation))]
        const check = await query(exact, constraints, true, Math.min(1200, Math.floor(limits.remaining() / 4)))
        if (check.result.status === "sat") {
          const confirmed = witnessReplay(exact, mod).witness(floatModel(check.result.model))
          if (confirmed && matchesObligation(fn, confirmed, violations)) return refuted(fn, confirmed, true)
        }
      }
      return refuted(fn, candidate.witness, false)
    }
  }
  // Speculative searches cannot exhaust the replay budget used to certify the solver result.
  const replay = witnessReplay(program, mod)
  const preErrors = program.obligations.slice(0, program.preObligations)
  if (preErrors.length !== 0) {
    const preCheck = obligationQuery(program, preErrors, [], query, opts.isolateAssertions ? evidence : undefined)
    const proof = await preCheck.solve()
    if (proof.result.status !== "unsat") {
      const failed = preCheck.failed(proof.result.model)
      const witness = proof.result.status === "sat" ? replay.witness(floatModel(proof.result.model)) : undefined
      if (witness?.failure.kind === "definedness" && matchesObligation(fn, witness, failed)) return refuted(fn, witness, true)
      return inconclusive(fn, failed[0]?.detail ?? errorReason(proof.result, "precondition definedness check"))
    }
    evidence.push(proof)
  }

  // A normal return can involve division even before the first statement.
  // Let the exact solver check one concrete input before asking it to
  // synthesize one. A failed guess says nothing about domain emptiness.
  const trial =
    root.exceptional && program.terms.enclosures.bounds.size
      ? sampleFloatBindings(program, (values) => (replay.feasible(values) ? new Map(values) : undefined), undefined, 96, limits.stop)
      : undefined
  const pinned = trial ? await query(program, [program.normalDomain, ...pinInputs(program, program, trial)], true, Math.min(500, Math.floor(limits.remaining() / 5))) : undefined
  const feasibility = pinned?.result.status === "sat" ? pinned : await query(program, [program.normalDomain])
  if (feasibility.result.status === "unsat")
    return inconclusive(fn, root.exceptional ? "vacuous contract rejected: no normal completion domain." : "vacuous contract rejected: preconditions are unsatisfiable.")
  if (feasibility.result.status !== "sat") return inconclusive(fn, errorReason(feasibility.result, "precondition satisfiability check"))
  const feasibleModel = floatModel(feasibility.result.model)
  if (!replay.feasible(feasibleModel) && sampleFloatBindings(program, (values) => (replay.feasible(values) ? true : undefined), feasibleModel, 512, limits.stop) !== true) {
    return inconclusive(fn, "the precondition model could not be realized by a typed JavaScript input.")
  }
  evidence.push(feasibility)

  // Explicit loop invariants can suffice even without strengthening.
  // Try all safety obligations and one complete rank per loop together
  // before searching for optional facts. A failed attempt cannot settle
  // a verdict, and no inferred hypothesis is enabled here.
  if (program.terms.enclosures.grid.hasSplit && program.loops.length && !opts.isolateAssertions && limits.remaining() > 250) {
    const { terms } = program
    const ranks = program.loops.map((loop) => loop.alternatives[0])
    if (ranks.every((rank) => rank !== undefined)) {
      const violation = terms.or(...program.obligations.slice(program.preObligations).map((o) => o.violation), ...ranks.flatMap((rank) => rank!.failures))
      const direct = await query(
        program,
        [...program.candidates.map(({ enabled }) => terms.not(enabled)), violation],
        false,
        Math.min(1500, Math.floor(limits.remaining() / 4)),
        true
      )
      if (direct.result.status === "unsat") return proved(fn, [...evidence, direct])
    }
  }
  const settings = await candidateSettings(program, query, limits)
  if (settings.evidence !== undefined) evidence.push(settings.evidence)
  const remainingObligations = program.obligations.slice(program.preObligations)
  let proof = obligationQuery(program, remainingObligations, settings.assumptions, query, opts.isolateAssertions ? evidence : undefined)
  const summary =
    program.terms.enclosures.bounds.size > 0 && !opts.isolateAssertions && limits.remaining() > 250
      ? await query(
          program,
          [...settings.assumptions, program.terms.or(...remainingObligations.map((o) => o.violation))],
          false,
          Math.min(1500, Math.floor(limits.remaining() / 4)),
          true
        )
      : undefined
  const combinedBudget =
    !opts.isolateAssertions && remainingObligations.length > 1
      ? Math.max(250, Math.min(remainingObligations.length >= 4 ? 4000 : Number.POSITIVE_INFINITY, Math.floor(limits.remaining() / 2)))
      : undefined
  const combinedProof =
    combinedBudget !== undefined ? obligationQuery(program, remainingObligations, settings.assumptions, (p, a, m, b, e) => query(p, a, m, b ?? combinedBudget, e)) : proof
  let discharge = summary?.result.status === "unsat" ? summary : await combinedProof.solve()
  if (discharge.result.status === "timeout" && !opts.isolateAssertions && remainingObligations.length > 1 && limits.remaining() > 250) {
    // Combined disjunction timed out: retry obligations independently so fast
    // clauses cannot be blocked by bit-blasting unrelated siblings together.
    proof = obligationQuery(program, remainingObligations, settings.assumptions, query, evidence, true)
    discharge = await proof.solve()
  }
  if (discharge.result.status !== "unsat") {
    const model = discharge.result.status === "sat" ? floatModel(discharge.result.model) : feasibleModel
    const witness = discharge.result.status === "sat" ? replay.witness(model) : undefined
    const failures = proof.failed(discharge.result.model)
    if (witness !== undefined) {
      // Prefer a completed postcondition witness when one exists with all
      // intervening source invariants holding. Keep any confirmed failure
      // if this secondary reachability search cannot find one.
      if (witness.failure.kind === "invariant" && program.loops.length > 0 && root.ensures.length > 0) {
        const reachable = await reachableRefutation(root, mod, query, true)
        if (reachable !== undefined) return refuted(fn, reachable.witness, reachable.matches)
      }
      return refuted(fn, witness, matchesObligation(fn, witness, failures))
    }
    const violation = failures[0]
    if (program.loops.length > 0 && discharge.result.status === "sat" && violation?.kind !== "unsupported") {
      const reachable = await reachableRefutation(program.root, mod, query)
      if (reachable !== undefined) return refuted(fn, reachable.witness, reachable.matches)
    }
    const sampled = sampleFloatBindings(program, replay.witness, model, 1024, limits.stop)
    if (sampled !== undefined && !limits.stop()) return refuted(fn, sampled, false)
    return inconclusive(
      fn,
      violation === undefined ? errorReason(discharge.result, "Float64 obligation check") : `${violation.detail} could not be certified, and no violating execution was replayed.`
    )
  }
  evidence.push(discharge)

  for (const loop of program.loops) {
    let proved: QueryEvidence | undefined
    let failure: string | undefined
    for (const rank of loop.alternatives) {
      const goals = [...settings.assumptions, program.terms.or(...rank.failures)]
      const bound =
        program.terms.enclosures.grid.hasSplit && limits.remaining() > 250
          ? await query(program, goals, false, Math.min(1500, Math.floor(limits.remaining() / 3)), true)
          : undefined
      const attempt = bound?.result.status === "unsat" ? bound : await query(program, goals)
      if (attempt.result.status === "unsat") {
        proved = attempt
        break
      }
      if (attempt.result.status === "sat") {
        const witness = replay.witness(floatModel(attempt.result.model))
        if (witness !== undefined) return refuted(fn, witness, rank.declared && witness.failure.kind === "progress")
      }
      failure = `${rank.detail}: ${attempt.result.reason ?? attempt.result.status}`
    }
    if (proved === undefined) {
      const witness = sampleFloatBindings(program, replay.witness, feasibleModel, 512, limits.stop)
      if (witness !== undefined && !limits.stop()) return refuted(fn, witness, false)
      return inconclusive(fn, `loop progress could not be established${failure === undefined ? "." : ` (${failure}).`}`)
    }
    evidence.push(proved)
  }

  return proved(fn, evidence)
}

const proved = (fn: IrFunction, evidence: readonly QueryEvidence[]): FpProbeOutcome => {
  return {
    ...subject(fn),
    verdict: "proved",
    queryDigest: computeDigest(JSON.stringify(evidence.map((item) => item.script))),
    assertionCount: evidence.reduce((total, item) => total + item.result.assertionCount, 0),
  }
}

const reachableRefutation = async (
  root: IrFunction,
  mod: IrModule,
  query: Query,
  postOnly = false
): Promise<{ readonly witness: FpWitness; readonly matches: boolean } | undefined> => {
  let program: FpProgram
  try {
    program = new FpProgram(root, mod, postOnly ? 8 : 24)
  } catch (error) {
    if (error instanceof FpProgramLimit) return undefined
    throw error
  }
  const obligations = program.obligations.filter(
    (item) => item.kind === "postcondition" || (!postOnly && (item.kind === "assertion" || item.kind === "definedness" || (item.kind === "invariant" && item.clause !== undefined)))
  )
  if (obligations.length === 0) return undefined
  const proof = obligationQuery(program, obligations, [], query)
  try {
    const attempt = await proof.solve()
    if (attempt.result.status !== "sat") return undefined
    const witness = witnessReplay(program, mod).witness(floatModel(attempt.result.model))
    if (witness === undefined || (postOnly && witness.failure.kind !== "postcondition")) return undefined
    return { witness, matches: matchesObligation(root, witness, proof.failed(attempt.result.model)) }
  } catch (error) {
    if (error instanceof FpProgramLimit) return undefined
    throw error
  }
}

type CheckedProbe = FpProbeOutcome & { readonly dafnyName: string }

export const probeFloat64Contracts = async (fns: readonly IrFunction[], opts: FpProbeOptions = {}): Promise<readonly CheckedProbe[]> => {
  const outcomes: CheckedProbe[] = []
  for (const fn of fns) {
    try {
      outcomes.push({ ...(await verifyFloat64(fn, getModule(fn, opts), opts)), dafnyName: fn.dafnyName })
    } catch (error) {
      if (!(error instanceof FpProgramLimit)) throw error
      outcomes.push({ ...inconclusive(fn, error.message), dafnyName: fn.dafnyName })
    }
  }
  return outcomes
}
