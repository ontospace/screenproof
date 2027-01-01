// Shared LinearSpec adapter for Z3 and Bayleaf, with independent domain feasibility and exact witness replay.
import { emitLayoutAssumptionsSmt2, emitLayoutDafny, emitLayoutSmt2, layoutIdentifiers, lowerLinearSpec, validateLinearSpec, type LinearSpec } from "../check/layout/constraints"
import { checkExactLayout, checkLinearAssumptions, formatLinearWitness, replayLinearWitness, type LinearWitness } from "../check/layout/linear-proof"
import { divRat, formatRat, negateRat, parseRat, type Rational } from "../check/layout/rational"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import { proveDafnyWithBayleaf, type BayleafBackend } from "./bayleaf"
import type { VcCache } from "./cache"
import { runZ3Smt2 } from "./smt"
import { hasFreeSymbolicTerms } from "./vacuity"

export type LinearSolverBackend = "auto" | "smt" | "bayleaf"

export interface SolveLinearOptions {
  readonly backend?: LinearSolverBackend
  readonly bayleafBackend?: BayleafBackend
  readonly ruleId?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly z3Path?: string
  readonly bayleafPath?: string
}

export interface SolveLinearResult {
  readonly ok: boolean
  readonly status: "proved" | "refuted" | "unknown" | "timeout" | "unavailable" | "invalid" | "infeasible"
  readonly backendUsed?: "smt" | "bayleaf"
  readonly query: string
  readonly queryDigest: string
  readonly model?: string
  readonly witness?: LinearWitness
  readonly assumptionWitness?: LinearWitness
  readonly violated?: readonly string[]
  readonly counterexample?: string
  readonly reason?: string
  readonly receipt?: EngineReceipt
  readonly cached?: boolean
}

const solverOptions = (opts: SolveLinearOptions, ruleId: string) => ({
  ruleId,
  seed: opts.seed ?? 0,
  timeoutMs: opts.timeoutMs,
  cache: opts.cache,
  signal: opts.signal,
  z3Path: opts.z3Path,
})

const evaluateModelTerm = (next: () => string | undefined, depth = 0): Rational | undefined => {
  if (depth > 16) return undefined
  const token = next()
  if (token === undefined) return undefined
  if (token !== "(") return parseRat(token)
  const operation = next()
  const left = evaluateModelTerm(next, depth + 1)
  if (left === undefined) return undefined
  if (operation === "-" && next() === ")") return negateRat(left)
  if (operation !== "/") return undefined
  const right = evaluateModelTerm(next, depth + 1)
  if (right === undefined || right[0] === 0n || next() !== ")") return undefined
  return divRat(left, right)
}

const readSmtWitness = (spec: LinearSpec, model: string | undefined): LinearWitness | undefined => {
  if (model === undefined || model.length > 1_000_000) return undefined
  const assignment = new Map<string, string>()
  const ids = layoutIdentifiers(spec.variables.map(({ name }) => name))
  const term = /\s*(\(|\)|[^\s()]+)/y
  const next = (): string | undefined => term.exec(model)?.[1]
  for (const form of model.matchAll(/\(define-fun\s+([A-Za-z][A-Za-z0-9_]*)\s+\(\s*\)\s+Real\s+/g)) {
    term.lastIndex = form.index + form[0].length
    const value = evaluateModelTerm(next)
    if (value === undefined || next() !== ")" || assignment.has(form[1]!)) return undefined
    assignment.set(form[1]!, formatRat(value))
  }
  // An unconstrained variable may be omitted. Replay checks whether zero is valid.
  return Object.fromEntries([...ids].map(([name, id]) => [name, assignment.get(id) ?? "0"]))
}

const refutation = (spec: LinearSpec, model?: string): Pick<SolveLinearResult, "witness" | "violated" | "counterexample"> | undefined => {
  let witness = readSmtWitness(spec, model)
  let replay = witness === undefined ? undefined : replayLinearWitness(spec, witness)
  if (!replay?.feasible || replay.violated.length === 0) {
    const check = checkExactLayout(lowerLinearSpec(spec)).checks.find((item) => item.status === "refuted")
    if (check?.status !== "refuted") return undefined
    witness = check.witness
    replay = replayLinearWitness(spec, witness)
  }
  if (witness === undefined || !replay.feasible || replay.violated.length === 0) return undefined
  return { witness, violated: replay.violated, counterexample: formatLinearWitness(witness) }
}

const solveViaSmt = async (spec: LinearSpec, ruleId: string, opts: SolveLinearOptions, assumptionWitness: LinearWitness): Promise<SolveLinearResult> => {
  const query = emitLayoutSmt2(spec)
  const base = { query, queryDigest: computeDigest(query), backendUsed: "smt" as const, assumptionWitness }
  const isClosed = !hasFreeSymbolicTerms(query)
  const res = await runZ3Smt2(query, { ...solverOptions(opts, ruleId), logic: spec.logic, skipVacuityCheck: isClosed })
  const model = lowerLinearSpec(spec)
  const assertionCount = model.assumptions.length + 1
  if ((res.status === "sat" || res.status === "unsat") && res.assertionCount !== assertionCount) {
    return { ...base, ok: false, status: "unknown", reason: "The SMT solver did not check the complete layout query." }
  }
  if (res.status === "unsat") {
    let receipt = res.receipt
    // A closed numeric claim is still a concrete geometry obligation. Its
    // exact evaluation and feasible domain independently check the SMT result.
    if (receipt === undefined && isClosed) {
      const exact = checkExactLayout(model)
      if (exact.checks.length === model.obligations.length && exact.checks.every(({ status }) => status === "proved")) {
        receipt = mintEngineReceipt({ ruleId, engine: "smt", status: "unsat", queryDigest: base.queryDigest, assertionCount })
      }
    }
    if (receipt !== undefined) return { ...base, ok: true, status: "proved", receipt, cached: res.cached }
  }
  if (res.status === "sat") {
    const witness = refutation(spec, res.model)
    if (witness === undefined) return { ...base, ok: false, status: "unknown", reason: "The SMT counterexample could not be replayed against the layout model." }
    return {
      ...base,
      ...witness,
      ok: false,
      status: "refuted",
      model: res.model,
      receipt: res.receipt ?? (isClosed ? mintEngineReceipt({ ruleId, engine: "smt", status: "sat", queryDigest: base.queryDigest, assertionCount }) : undefined),
      cached: res.cached,
      reason: "The replayed assignment violates the declared linear obligations.",
    }
  }
  const status = res.status === "timeout" || res.status === "unavailable" ? res.status : "unknown"
  return { ...base, ok: false, status, reason: res.reason ?? "SMT did not return a complete layout decision.", cached: res.cached }
}

const solveViaBayleaf = async (spec: LinearSpec, ruleId: string, opts: SolveLinearOptions, assumptionWitness: LinearWitness): Promise<SolveLinearResult> => {
  const query = emitLayoutDafny(spec)
  const base = { query, queryDigest: computeDigest(query), backendUsed: "bayleaf" as const, assumptionWitness }
  const res = await proveDafnyWithBayleaf(query, {
    ...solverOptions(opts, ruleId),
    skipVacuityCheck: !hasFreeSymbolicTerms(emitLayoutSmt2(spec)),
    fileName: "layout.dfy",
    backend: opts.bayleafBackend ?? "auto",
    bayleafPath: opts.bayleafPath,
  })
  if (res.status === "verified" && res.receipt !== undefined) {
    return { ...base, ok: true, status: "proved", receipt: res.receipt, cached: res.cached }
  }
  if (res.status === "sat") {
    if (opts.signal?.aborted) return { ...base, ok: false, status: "timeout", reason: "Layout verification was cancelled." }
    const witness = refutation(spec, res.counterexample)
    if (witness !== undefined && res.assertionCount > 0 && res.members.some((member) => member.outcome === "Errors")) {
      return {
        ...base,
        ...witness,
        ok: false,
        status: "refuted",
        receipt: mintEngineReceipt({ ruleId, engine: "bayleaf", status: "sat", queryDigest: base.queryDigest, assertionCount: res.assertionCount }),
        cached: res.cached,
        reason: "The replayed assignment violates the declared linear obligations.",
      }
    }
    // If the Bayleaf result could not be replayed, an independent SMT
    // refutation must retain its own query, solver identity, and receipt.
    const alternate = await solveViaSmt(spec, ruleId, opts, assumptionWitness)
    if (alternate.status === "refuted" && alternate.receipt !== undefined) return alternate
    if (opts.signal?.aborted || alternate.status === "timeout") return { ...base, ok: false, status: "timeout", reason: alternate.reason }
    return { ...base, ok: false, status: "unknown", reason: "The Bayleaf counterexample could not be replayed and SMT did not establish a refutation." }
  }
  const status = res.status === "timeout" || res.status === "unavailable" ? res.status : "unknown"
  return { ...base, ok: false, status, reason: res.reason ?? "Bayleaf did not return a complete layout decision.", cached: res.cached }
}

/** Decide the nonempty domain first, then refute the exact conjunction with the selected engine. */
export const solveLinearSpec = async (spec: LinearSpec, opts: SolveLinearOptions = {}): Promise<SolveLinearResult> => {
  const ruleId = opts.ruleId ?? `screenproof/linear/${spec.name}`
  const diagnostics = validateLinearSpec(spec)
  if (diagnostics.length > 0 || lowerLinearSpec(spec).obligations.length === 0) {
    return {
      ok: false,
      status: "invalid",
      query: "",
      queryDigest: computeDigest(spec.name),
      reason: diagnostics.map((diagnostic) => diagnostic.message).join(". ") || "A layout proof requires at least one obligation.",
    }
  }
  const assumptionsQuery = emitLayoutAssumptionsSmt2(spec)
  const domain = { query: assumptionsQuery, queryDigest: computeDigest(assumptionsQuery) }
  if (opts.signal?.aborted) return { ...domain, ok: false, status: "timeout", reason: "Layout verification was cancelled." }
  const assumptions = checkLinearAssumptions(spec)
  if (assumptions.status === "infeasible") return { ...domain, ok: false, status: "infeasible", reason: "No feasible assignment satisfies the layout assumptions." }
  let witness = assumptions.status === "feasible" ? assumptions.witness : undefined
  if (witness === undefined) {
    const feasibility = await runZ3Smt2(assumptionsQuery, { ...solverOptions(opts, `${ruleId}/domain`), logic: spec.logic, skipVacuityCheck: true })
    if (feasibility.status === "unsat") return { ...domain, ok: false, status: "infeasible", reason: "No feasible assignment satisfies the layout assumptions." }
    if (feasibility.status !== "sat") {
      const status = feasibility.status === "timeout" || feasibility.status === "unavailable" ? feasibility.status : "unknown"
      return { ...domain, ok: false, status, reason: feasibility.reason ?? "Could not establish that the layout assumptions are feasible." }
    }
    witness = readSmtWitness(spec, feasibility.model)
    if (witness === undefined || !replayLinearWitness(spec, witness).feasible) {
      return { ...domain, ok: false, status: "unknown", reason: "The SMT assignment did not replay against the layout assumptions." }
    }
  }
  if (opts.backend === "bayleaf") return solveViaBayleaf(spec, ruleId, opts, witness)
  const smt = await solveViaSmt(spec, ruleId, opts, witness)
  if (opts.backend === "smt" || smt.status === "proved" || smt.status === "refuted" || smt.status === "timeout") return smt
  const bayleaf = await solveViaBayleaf(spec, ruleId, opts, witness)
  return bayleaf.status === "unavailable" && smt.status !== "unavailable" ? smt : bayleaf
}
