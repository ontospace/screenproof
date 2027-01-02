// QF_FP decisions and replay of witnesses through the lowered JavaScript terms.
import { computeDigest } from "../../receipt"
import { readFloatBindings } from "../float-bindings"
import { runZ3Smt2, type SmtRunResult } from "../smt"
import { integerSeed, repairGuard, seedFromGuards } from "./float-candidate"
import { encodeFloatOrder } from "./float-order"
import { encodeIntegerFragment } from "./float-integer-fragment"
import { all, constOf, encodeTerms, evalTerm, keyOfTerm, type FloatLogic, type Scalar, type SymbolTerm, type Term } from "./float-terms"
import type { AutoProofOptions, AutoProofRuleId } from "./types"

export interface FpDecision {
  readonly status: "sat" | "unsat" | "inconclusive"
  readonly level?: "smt-proved" | "static-ir-proved"
  readonly witness?: ReadonlyMap<SymbolTerm, Scalar>
  readonly reason?: string
  readonly digest?: string
  readonly logic?: "QF_FP" | "QF_LIA" | "QF_NIA"
  readonly encoding?: "QF_FPBV"
  readonly projection?: "word-range"
}

// Inconsistent assumptions are expected here. Deduplicate only identical
// solver scripts inside this invocation. Witnesses are replayed on each path.
const session = Symbol("float queries")
type QueryMemo = {
  readonly decided: Map<string, SmtRunResult>
  readonly timedOut: Map<string, { readonly result: SmtRunResult; readonly attempts: number }>
  readonly active: Map<string, Promise<SmtRunResult>>
}
interface SolverOptions extends AutoProofOptions {
  readonly [session]?: QueryMemo
}
export const beginQueries = (opts: AutoProofOptions): SolverOptions => ({
  ...opts,
  [session]: { decided: new Map(), timedOut: new Map(), active: new Map() },
})
const boundaries = [
  0,
  -0,
  1,
  -1,
  0.5,
  -0.5,
  1.5,
  2,
  -2,
  3,
  8,
  10,
  Number.MIN_VALUE,
  -Number.MIN_VALUE,
  1e-200,
  2 ** -1022,
  2 ** 31 - 1,
  2 ** 31,
  2 ** 32 - 1,
  2 ** 32,
  2 ** 52,
  2 ** 53,
  2 ** 54,
  -(2 ** 54),
  Number.MAX_VALUE,
  -Number.MAX_VALUE,
  NaN,
  Infinity,
  -Infinity,
] as const

const replays = (facts: readonly Term[], goal: Term, model: ReadonlyMap<string, Scalar>): boolean => {
  const memo = new Map<Term, Scalar | undefined>()
  return facts.every((f) => evalTerm(f, model, memo) === true) && evalTerm(goal, model, memo) === true
}

// Strict numeric equality is symmetric even for NaN and signed zero.
// Untyped entry checks wrap it with a definedness test. Keep that test
// intact, normalizing only the lookup key for the equality.
const comparisonKey = (test: Term): string => {
  if (test.kind === "op" && test.op === "eq") return "eq:" + test.args.map(keyOfTerm).sort().join(":")
  return keyOfTerm(test)
}
const opposingGuards = (facts: readonly Term[], goal: Term): [Term, Term] | undefined => {
  const seen = new Map<string, Term>()
  let conflict: [Term, Term] | undefined
  for (const fact of [...facts, goal]) {
    if (fact.kind !== "op") continue
    const negated = fact.op === "not"
    const test = negated ? fact.args[0]! : fact
    const key = test.kind === "op" && test.op === "and" ? "and:" + test.args.map(comparisonKey).join(":") : comparisonKey(test)
    const previous = seen.get(key)
    if (previous?.kind === "op" && (previous.op === "not") !== negated) {
      if (fact === goal) return [previous, fact]
      conflict ??= [previous, fact]
    }
    seen.set(key, fact)
  }
  return conflict
}

const concreteCandidate = (facts: readonly Term[], goal: Term, vars: readonly SymbolTerm[], allowOpaque: boolean): Map<string, Scalar> | undefined => {
  if (vars.length > 12) return undefined
  const opaque = allowOpaque ? [] : vars.filter((v) => !v.input)
  const constants = new Set<number>()
  const visited = new Set<Term>()
  const collect = (node: Term): void => {
    if (visited.has(node)) return
    visited.add(node)
    if (node.kind === "op") for (const a of node.args) collect(a)
    if (node.kind === "literal" && typeof node.value === "number" && Number.isFinite(node.value)) constants.add(node.value)
  }
  for (const fact of facts) collect(fact)
  collect(goal)
  const candidates = [...boundaries, ...[...constants].slice(0, 20).flatMap((n) => [n, n - 1, n + 1, n + 0.5])]
  const choices = vars.map((v) => (v.sort === "Bool" ? [false, true] : candidates))
  const fits = (m: ReadonlyMap<string, Scalar>): boolean => {
    const memo = new Map<Term, Scalar | undefined>()
    if (!facts.every((f) => evalTerm(f, m, memo) === true) || evalTerm(goal, m, memo) !== true) return false
    if (!opaque.length) return true
    const inputs = new Map(m)
    for (const v of opaque) inputs.delete(v.id)
    return replays(facts, goal, inputs)
  }
  const model = new Map<string, Scalar>(vars.map(({ id, sort }) => [id, sort === "Bool" ? false : 0]))
  const tryUniform = (fill: number): Map<string, Scalar> | undefined => {
    for (const v of vars) model.set(v.id, v.sort === "Bool" ? fill !== 0 : fill)
    return fits(model) ? model : undefined
  }
  for (const fill of candidates) {
    const found = tryUniform(fill)
    if (found !== undefined) return found
  }
  for (const base of [0, 1, 2, -1]) {
    tryUniform(base)
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i]!
      for (const value of choices[i]!) {
        model.set(v.id, value)
        if (fits(model)) return model
      }
      model.set(v.id, v.sort === "Bool" ? base !== 0 : base)
    }
  }
  // Close neighbours of constants often give the shortest execution
  // reaching a failing iteration. Pins still have to pass replay and SMT.
  for (const c of [...constants].slice(0, 16)) {
    if (!Number.isSafeInteger(c)) continue
    for (const later of [c + 1, c - 1]) {
      for (const v of vars) model.set(v.id, v.sort === "Bool" ? false : c)
      for (const v of vars)
        if (v.sort === "Float64") {
          model.set(v.id, later)
          if (fits(model)) return model
          model.set(v.id, c)
        }
    }
  }
  // A small Cartesian prefix covers independent controls such as array length and a fractional index.
  let fuel = 1500
  const search = (i: number): boolean => {
    if (fuel <= 0) return false
    if (i === vars.length) {
      fuel--
      return fits(model)
    }
    const v = vars[i]!
    for (const value of choices[i]!.slice(0, vars.length <= 2 ? 28 : 7)) {
      model.set(v.id, value)
      if (search(i + 1)) return true
      if (fuel <= 0) break
    }
    return false
  }
  return search(0) ? model : undefined
}

export const witnessText = (witness: FpDecision["witness"]): string | undefined => {
  if (witness === undefined || witness.size === 0) return undefined
  const nullish = new Map<string, "null" | "undefined">()
  for (const [sym, v] of witness) {
    const flag = /^(.*) is (null|undefined)$/.exec(sym.label)
    if (v === true && flag !== null) nullish.set(flag[1]!, flag[2] as "null" | "undefined")
  }
  const lines = [...witness].flatMap(([sym, val]) => {
    if (nullish.has(sym.label) || / is (null|undefined)$/.test(sym.label)) return []
    return [`${sym.label} = ${Object.is(val, -0) ? "-0" : String(val)}`]
  })
  return [...lines, ...[...nullish].map(([name, type]) => `${name} = ${type}`)].join(", ") || undefined
}

/** Decide feasibility. The caller separately decides path feasibility before claiming a safety proof. */
export const decideFloat = async (
  opts: AutoProofOptions,
  code: AutoProofRuleId,
  facts: readonly Term[],
  goal: Term,
  mode: "witness" | "universal" = "witness"
): Promise<FpDecision> => {
  // Allocation order, another module, or the enclosing caller should not
  // make identical VCs miss the cache. Alpha-convert symbols in first-use
  // order and map concrete model bindings back to their original names.
  const terms = new Map<Term, Term>(),
    symbols = new Map<string, SymbolTerm>(),
    original = new Map<string, SymbolTerm>()
  const canonical = (t: Term): Term => {
    if (t.kind === "literal") return t
    if (t.kind === "symbol") {
      const existing = symbols.get(t.id)
      if (existing) return existing
      const id = "spv_" + symbols.size
      const next = { ...t, id }
      symbols.set(t.id, next)
      original.set(id, t)
      return next
    }
    const old = terms.get(t)
    if (old) return old
    const result = { ...t, args: t.args.map(canonical) }
    terms.set(t, result)
    return result
  }
  const answer = await solveFormula(opts, code, facts.map(canonical), canonical(goal), mode)
  if (!answer.witness) return answer
  return { ...answer, witness: new Map([...answer.witness].map(([sym, v]) => [original.get(sym.id)!, v])) }
}

const solveFormula = async (opts: SolverOptions, code: AutoProofRuleId, facts: readonly Term[], goal: Term, mode: "witness" | "universal" = "witness"): Promise<FpDecision> => {
  if (opts.signal?.aborted) return { status: "inconclusive", reason: "analysis was cancelled" }
  const target = all([...facts, goal])
  const constant = constOf(target)
  if (typeof constant === "boolean" && (mode === "universal" || opts.skipSmt || goal.kind === "literal" || facts.length === 0))
    return { status: constant ? "sat" : "unsat", level: "static-ir-proved" }
  const encoded = encodeTerms(facts, goal)
  const symbols = [...encoded.symbols.values()]
  const guided = (projection?: string) => {
    const model = seedFromGuards(facts, goal, symbols, projection)
    const accept = () => {
      if (!replays(facts, goal, model)) return false
      if (mode === "universal" || symbols.every((sym) => sym.input)) return true
      const inputs = new Map(model)
      for (const sym of symbols) if (!sym.input) inputs.delete(sym.id)
      return replays(facts, goal, inputs)
    }
    if (accept() || repairGuard(facts, goal, model, accept)) return model
    return undefined
  }
  const pins =
    mode === "universal" ? (guided() ?? concreteCandidate(facts, goal, symbols, true)) : (concreteCandidate(facts, goal, symbols, false) ?? (opts.skipSmt ? undefined : guided()))
  if (opts.skipSmt) {
    if (pins !== undefined && mode === "witness")
      return {
        status: "sat",
        level: "static-ir-proved",
        witness: new Map(symbols.filter((sym) => sym.input).map((sym) => [sym, pins.get(sym.id)!])),
      }
    return { status: "inconclusive", reason: "SMT was skipped" }
  }
  // Universal checks need UNSAT for proof. A replayed satisfying
  // assignment alone refutes the candidate, or proves feasibility.
  if (pins && mode === "universal") return { status: "sat", level: "static-ir-proved" }
  const query = async (script: string, logic: FloatLogic | "QF_LIA" | "QF_NIA") => {
    const memo = opts[session]
    const key = logic + " " + script
    const budgetKey = `${opts.smtTimeoutMs ?? "default"}:${key}`
    const previous = memo?.decided.get(key)
    const timedOut = memo?.timedOut.get(budgetKey)
    if (previous !== undefined) return previous
    // A single timeout can be due to scheduling. Let a repeated obligation
    // try the exact same query once more at its requested budget. Identical
    // unresolved queries stay open and cannot discharge a later obligation.
    if (timedOut !== undefined && timedOut.attempts >= 2) return timedOut.result
    const active = memo?.active.get(budgetKey)
    if (active !== undefined) return active
    const run = runZ3Smt2(script, {
      // Feasibility is checked explicitly by the caller. A contradictory guard is a result,
      // never a premise used to certify a property on an executable path.
      logic,
      skipVacuityCheck: true,
      ruleId: code,
      ...(opts.smtTimeoutMs !== undefined ? { timeoutMs: opts.smtTimeoutMs } : {}),
      ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    })
    memo?.active.set(budgetKey, run)
    try {
      const response = await run
      if (memo && script.length < 64000 && !opts.signal?.aborted) {
        if (response.status === "sat" || response.status === "unsat") {
          if (memo.decided.size >= 2048) memo.decided.delete(memo.decided.keys().next().value!)
          memo.decided.set(key, response)
        } else if (response.status === "timeout") {
          if (memo.timedOut.size >= 2048) memo.timedOut.delete(memo.timedOut.keys().next().value!)
          memo.timedOut.set(budgetKey, { result: response, attempts: (timedOut?.attempts ?? 0) + 1 })
        }
      }
      return response
    } finally {
      memo?.active.delete(budgetKey)
    }
  }
  if (pins === undefined) {
    // Separate occurrences of a test can have congruent operands. Try
    // their conjunction in isolation before bit-blasting unrelated terms.
    // Shape is only a search key. The solver checks both actual predicates.
    const pair = opposingGuards(facts, goal)
    if (pair) {
      const part = encodeTerms([pair[0]], pair[1])
      if (part.logic === "QF_FPBV") {
        // Repeated observations of a word share a numeric rank. Its
        // precise bits do not matter if the comparisons alone conflict.
        const ranks = encodeFloatOrder([pair[0]], pair[1], true)
        if (ranks && (await query(ranks, "QF_LIA")).status === "unsat") {
          return { status: "unsat", level: "smt-proved", digest: computeDigest(ranks), logic: "QF_LIA" }
        }
      }
      const script = part.script(undefined, false)
      if (!part.refuteOnly && (await query(script, part.logic)).status === "unsat") {
        return { status: "unsat", level: "smt-proved", digest: computeDigest(script), logic: "QF_FP", ...(part.logic === "QF_FPBV" ? { encoding: part.logic } : {}) }
      }
    }
    const integerScript = encodeIntegerFragment(facts, goal)
    if (integerScript !== undefined) {
      const seekSeed = mode === "universal" && !integerScript.exact
      const script = seekSeed ? integerScript.script + "\n(get-model)" : integerScript.script
      const result = await query(script, integerScript.logic)
      if (result.status === "unsat" || (result.status === "sat" && mode === "universal" && integerScript.exact)) {
        return { status: result.status, level: "smt-proved", digest: computeDigest(script), logic: integerScript.logic }
      }
      if (seekSeed && result.status === "sat" && result.model) {
        if (guided(result.model)) return { status: "sat", level: "static-ir-proved" }
        if (integerScript.logic === "QF_NIA") {
          // Pin just the projected factors and let the exact solver
          // choose any remaining controls, element values and aliases.
          // Only a satisfying completion of the full path transfers.
          const fixed = integerSeed(result.model)
          if (fixed.size) {
            const completion = encoded.script(fixed, false)
            if ((await query(completion, encoded.logic)).status === "sat") {
              return { status: "sat", level: "smt-proved", logic: "QF_FP", digest: computeDigest(completion), ...(encoded.logic === "QF_FPBV" ? { encoding: encoded.logic } : {}) }
            }
          }
        }
      }
    }
    const order = encodeFloatOrder(facts, goal)
    if (order !== undefined && (await query(order, "QF_LIA")).status === "unsat") {
      return { status: "unsat", level: "smt-proved", digest: computeDigest(order), logic: "QF_LIA" }
    }
  }
  if (mode === "universal" && encoded.logic === "QF_FPBV") {
    const projection = encodeTerms(facts, goal, true)
    if (projection.projectedWords && !projection.refuteOnly) {
      const script = projection.script(undefined, false)
      const answer = await query(script, projection.logic)
      if (answer.status === "unsat") {
        return {
          status: "unsat",
          level: "smt-proved",
          digest: computeDigest(script),
          logic: "QF_FP",
          projection: "word-range",
          ...(projection.logic === "QF_FPBV" ? { encoding: projection.logic } : {}),
        }
      }
    }
  }
  const exactScript = encoded.script(pins, mode === "witness")
  let usedScript = exactScript
  let result = await query(exactScript, encoded.logic)
  if (pins !== undefined && result.status !== "sat") {
    // Rejecting one candidate never discharges the unrestricted obligation.
    if (opts.signal?.aborted) return { status: "inconclusive", reason: "cancelled before solving the unrestricted path" }
    usedScript = encoded.script(undefined, mode === "witness")
    result = await query(usedScript, encoded.logic)
  }
  if (result.status !== "sat" && result.status !== "unsat") return { status: "inconclusive", reason: result.reason ?? `Z3 ${result.status}` }
  const evidence = {
    level: "smt-proved",
    digest: computeDigest(usedScript),
    logic: "QF_FP",
    ...(encoded.logic === "QF_FPBV" ? { encoding: encoded.logic } : {}),
  } as const
  if (result.status === "unsat") {
    return encoded.refuteOnly ? { status: "inconclusive", reason: "operator has implementation-dependent rounding" } : { status: "unsat", ...evidence }
  }
  if (mode === "universal") return { status: "sat", ...evidence }
  const solverModel = readFloatBindings(result.model ?? "", "")
  // Z3 may reduce irrelevant declarations away. Fill only from an already validated pin.
  const model = new Map<string, Scalar>([...(usedScript === exactScript ? (pins ?? []) : []), ...solverModel])
  if (!replays(facts, goal, model)) {
    return { status: "inconclusive", reason: "solver assignment did not replay under JavaScript semantics" }
  }
  // A decisive short circuit (e.g. an invalid array index) can make an
  // opaque element irrelevant. Validate the entire path again with all
  // opaque values removed before allowing a concrete witness.
  for (const sym of symbols) if (!sym.input) model.delete(sym.id)
  if (!replays(facts, goal, model)) {
    return { status: "inconclusive", reason: "path depends on an opaque call, an abstract heap read, or a widened loop state" }
  }
  // Drop don't-care inputs only when the remaining assignment still
  // replays. This avoids printing e.g. a fictitious second array element
  // for a one-element counterexample.
  if (model.size <= 32)
    for (const [id, v] of [...model]) {
      model.delete(id)
      if (!replays(facts, goal, model)) model.set(id, v)
    }
  return {
    status: "sat",
    ...evidence,
    witness: new Map(symbols.flatMap((sym) => (model.has(sym.id) ? [[sym, model.get(sym.id)!] as const] : []))),
  }
}
