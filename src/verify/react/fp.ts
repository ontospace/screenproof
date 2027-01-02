import { readFloatBindings } from "../float-bindings"
import { all, choose, constOf, encodeTerms, evalTerm, literal, not, term, TRUE, type Scalar, type SymbolTerm, type Term } from "../auto-proof/float-terms"
import type { VcCache } from "../cache"
import { computeDigest, type EngineReceipt } from "../../receipt"
import { literal as js, describeValue, type Atom, type Choice, type Operator, type Runtime, type Value } from "./model"
import { findPathWitness } from "./evidence"
import { ScalarDomains, replayPredicates, replayValue } from "./scalar-domains"
import { atomLeaves, concrete } from "./values"

export type ReactSmtRunner = typeof import("../smt").runZ3Smt2

export interface DecisionOptions {
  readonly cache?: VcCache
  readonly runSmt?: ReactSmtRunner
}
type FpModel = { readonly variables: Map<string, SymbolTerm>; readonly domains: ScalarDomains }
type Decision =
  | { readonly status: "unsat"; readonly infeasible?: true; readonly receipt?: EngineReceipt }
  | { readonly status: "sat"; readonly assignments?: ReadonlyMap<string, Value>; readonly witness?: string; readonly receipt?: EngineReceipt }
  | { readonly status: "inconclusive"; readonly reason: string }

const OPS: Partial<Record<Operator, Parameters<typeof term>[0]>> = {
  "+": "plus",
  "-": "minus",
  "*": "times",
  "/": "divide",
  "%": "mod",
  "<": "lt",
  "<=": "le",
  ">": "gt",
  ">=": "ge",
  "===": "eq",
  "!==": "eq",
  same: "same",
  trunc: "trunc",
  floor: "floor",
  ceil: "ceil",
  abs: "abs",
  finite: "finite",
  integer: "integer",
  safe: "safe",
}

const valueSort = (v: Value): Term["sort"] | undefined => {
  if (v.kind === "state-read") return valueSort(v.current)
  if (v.kind === "atom") return v.type === "boolean" ? "Bool" : v.type === "number" ? "Float64" : undefined
  if (v.kind === "literal") return typeof v.value === "boolean" ? "Bool" : typeof v.value === "number" ? "Float64" : undefined
  if (v.kind === "calc") {
    if (["and", "or", "!", "truth", "nullish", "same", "==", "===", "!=", "!==", "<", "<=", ">", ">=", "finite", "integer", "safe"].includes(v.op)) return "Bool"
    if (["-", "*", "/", "%", "trunc", "floor", "ceil", "abs"].includes(v.op)) return "Float64"
    if (v.op === "+" && (v.args.length === 1 || v.args.every((a) => valueSort(a) === "Float64"))) return "Float64"
  }
  return undefined
}

const symbol = (model: FpModel, x: Atom, sort: Term["sort"]): SymbolTerm | undefined => {
  const known = model.variables.get(x.id)
  if (known !== undefined) return known.sort === sort ? known : undefined
  const v = { kind: "symbol" as const, sort, id: `spv_${model.variables.size}`, label: x.label, input: x.origin !== "opaque" }
  model.variables.set(x.id, v)
  return v
}

const stringLeaf = (v: Value): Value => {
  const x = concrete(v)
  if (x.kind === "calc" && x.op === "string" && x.args.length === 1) {
    const a = concrete(x.args[0]!)
    if (a.kind === "atom" && a.type === "string") return a
  }
  return x
}
const stringCode = (m: FpModel, v: Value): Term | undefined => {
  const item = stringLeaf(v)
  if (item.kind === "atom" && item.type === "string") return symbol(m, item, "Float64")
  if (item.kind === "literal" && typeof item.value === "string") {
    const id = m.domains.code(item.value)
    return id === undefined ? undefined : literal(id)
  }
  return undefined
}

// JavaScript observes the sign of zero. +0 + a clears that sign, so
// reassociating (+0 + a) + b as a + b is wrong when a and b are both -0.
// Split the exact IEEE zero cases before bit-blasting the remaining add.
// Without a zero, adding +0 is the identity. NaNs compare via SameValue.
const sum = (a: Term, b: Term): Term => {
  const strip = (x: Term) =>
    x.kind === "op" && x.op === "plus" ? (Object.is(constOf(x.args[0]), 0) ? x.args[1] : Object.is(constOf(x.args[1]), 0) ? x.args[0] : undefined) : undefined
  const arg = strip(a) ?? strip(b)
  if (!arg) return term("plus", a, b)
  const other = strip(a) ? b : a
  const zero = literal(0)
  const xZero = term("zero", arg),
    yZero = term("zero", other)
  // Addition commutes under roundTiesToEven. Keep a single circuit
  // for swapped symbol pairs, including infinities and NaNs.
  const both = arg.kind === "symbol" && other.kind === "symbol" && arg.id > other.id ? term("plus", other, arg) : term("plus", arg, other)
  return choose(xZero, choose(yZero, zero, other), choose(yZero, arg, both))
}

const lower = (m: FpModel, v: Value, want?: Term["sort"]): Term | undefined => {
  if (v.kind === "state-read" || v.kind === "context-read") return lower(m, v.current, want)
  if (v.kind === "literal") {
    const actual = valueSort(v)
    return actual !== undefined && (want === undefined || want === actual) ? literal(v.value as Scalar) : undefined
  }
  if (v.kind === "atom") {
    const actual = valueSort(v)
    if (actual === undefined || (want !== undefined && actual !== want)) return undefined
    return symbol(m, v, actual)
  }
  if (v.kind !== "calc") return undefined
  const { op, args } = v
  const a = args[0]
  if (a === undefined) return undefined
  if ((op === "and" || op === "or") && args[1] !== undefined) {
    const l = lower(m, a, "Bool")
    const r = lower(m, args[1], "Bool")
    return l?.sort === "Bool" && r?.sort === "Bool" ? term(op, l, r) : undefined
  }
  if (op === "!" || op === "truth") {
    const text = stringCode(m, a)
    if (text !== undefined) {
      const empty = term("same", text, literal(m.domains.code("")!))
      return op === "!" ? empty : not(empty)
    }
    const lowered = lower(m, a)
    if (lowered === undefined) return undefined
    const bool = lowered.sort === "Bool" ? lowered : term("truth", lowered)
    return op === "!" ? not(bool) : bool
  }
  if (op === "-" && args.length === 1) {
    const inner = lower(m, a, "Float64")
    return inner === undefined ? undefined : term("neg", inner)
  }
  if (op === "+" && args.length === 1) {
    const inner = lower(m, a)
    return inner?.sort === "Bool" ? term("chooseNum", inner, literal(1), literal(0)) : inner
  }
  const f = OPS[op]
  const b = args[1]
  if (f === undefined) return undefined
  const scalarEqual = op === "===" || op === "!==" || op === "same"
  if (scalarEqual && b !== undefined) {
    const left = stringCode(m, a)
    const right = stringCode(m, b)
    if (left !== undefined && right !== undefined) {
      const equal = term("same", left, right)
      return op === "!==" ? not(equal) : equal
    }
    if (left !== undefined || right !== undefined) {
      return valueSort(left === undefined ? a : b) === undefined ? undefined : literal(op === "!==")
    }
  }
  const sa = valueSort(a)
  const sb = b === undefined ? undefined : valueSort(b)
  if (scalarEqual && sa !== undefined && sb !== undefined && sa !== sb) return literal(op === "!==")
  const sort = (scalarEqual ? (sa ?? sb) : "Float64") ?? "Float64"
  const left = lower(m, a, sort)
  const right = b === undefined ? undefined : lower(m, b, sort)
  if (left === undefined || (b !== undefined && right === undefined)) return undefined
  if (f === "plus" && right !== undefined) return sum(left, right)
  const form = b === undefined ? term(f, left) : term(scalarEqual && sort === "Bool" ? "same" : f, left, right!)
  return op === "!==" ? not(form) : form
}

const decideScalars = async (
  rt: Runtime,
  opts: DecisionOptions,
  rule: string,
  facts: readonly Choice[],
  goals: readonly Choice[],
  mode: "witness" | "universal"
): Promise<Decision> => {
  const run = opts.runSmt
  if (rt.options.skipSmt === true || run === undefined || rt.options.signal?.aborted === true)
    return { status: "inconclusive", reason: rt.options.signal?.aborted === true ? "cancelled" : "SMT disabled or unavailable" }
  const predicates = [...facts, ...goals]
  const domains = new ScalarDomains(predicates)
  const model: FpModel = { variables: new Map(), domains }
  const constraint = (choice: Choice): Term | undefined => {
    const lowered = lower(model, choice.test, "Bool")
    return lowered?.sort !== "Bool" ? undefined : choice.positive ? lowered : not(lowered)
  }
  const assumptions = facts.map(constraint)
  const targets = goals.map(constraint)
  if (assumptions.some((f) => f === undefined) || targets.some((f) => f === undefined))
    return { status: "inconclusive", reason: "path includes values or operators outside the IEEE-754/Boolean model" }
  const constraints = [...model.variables].flatMap(([id, x]) => domains.restrictions(domains.inputs.get(id)!, x))
  const known = [...constraints, ...(assumptions as Term[])]
  const goal = all(targets as Term[])
  const encoding = encodeTerms(known, goal)
  if (encoding.refuteOnly) return { status: "inconclusive", reason: "path uses an operator with unresolved rounding" }
  const feasibility = all(known)
  if (feasibility.kind === "literal" && feasibility.value === false) return { status: "unsat", infeasible: true }
  if (encoding.symbols.size === 0) {
    if (evalTerm(feasibility, new Map()) !== true) return { status: "unsat", infeasible: true }
    return evalTerm(goal, new Map()) === true ? { status: "sat", witness: "", assignments: new Map() } : { status: "unsat" }
  }
  const candidate = mode === "witness" ? findPathWitness(facts, goals) : undefined
  const pins = new Map<string, Scalar>()
  for (const [id, assign] of candidate?.assignments ?? []) {
    const variable = model.variables.get(id)
    const n = domains.pin(assign)
    if (variable !== undefined && n !== undefined) pins.set(variable.id, n)
  }
  const subject = rt.component.node.getSourceFile()
  const sourceDigest = computeDigest(subject.text)
  const query = (script: string, logic = encoding.logic) =>
    run(
      `; React TS source digest ${sourceDigest}; component ${rt.component.node.pos}:${rt.component.node.end}
${script}`,
      {
        logic,
        ruleId: rule,
        ...(rt.options.z3Path !== undefined ? { z3Path: rt.options.z3Path } : {}),
        timeoutMs: rt.options.timeoutMs ?? 2500,
        ...(rt.options.signal !== undefined ? { signal: rt.options.signal } : {}),
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      }
    )
  if (constOf(goal) === false) {
    // Constant folding can discharge a postcondition without submitting
    // a contradictory assertion. Do not count a reachability check as a
    // solver proof of that postcondition.
    if (constOf(feasibility) === true) return { status: "unsat" }
    const feasible = encodeTerms([], feasibility)
    const path = await query(feasible.script(), feasible.logic)
    if (path.status === "sat") return { status: "unsat" }
    if (path.status === "unsat") return { status: "unsat", infeasible: true }
    return { status: "inconclusive", reason: path.reason ?? "Path feasibility was undecided." }
  }
  let result = await query(encoding.script(pins))
  if (pins.size > 0 && result.status !== "sat") {
    pins.clear()
    result = await query(encoding.script())
  }
  // The solver rejects refutations on impossible paths. Ask for the
  // feasibility of the path itself, without treating an empty set as proof.
  if ((result.status === "unknown" || result.status === "unsat") && known.length > 0 && constOf(feasibility) === undefined) {
    const path = encodeTerms([], feasibility)
    if (path.symbols.size > 0) {
      const feasible = await query(path.script(), path.logic)
      if (feasible.status !== "sat" && feasible.status !== "unsat") return { status: "inconclusive", reason: feasible.reason ?? "Path feasibility was undecided." }
      if (feasible.status === "unsat") return { status: "unsat", infeasible: true, ...(feasible.receipt ? { receipt: feasible.receipt } : {}) }
    }
  }
  if (result.status === "unsat") return { status: "unsat", ...(result.receipt !== undefined ? { receipt: result.receipt } : {}) }
  // A missing executable cannot certify a universal statement. An exact
  // replay of every path and goal can still establish a concrete witness.
  if (result.status === "unavailable" && candidate && replayPredicates(predicates, candidate.assignments)) {
    return { status: "sat", witness: candidate.inputs, assignments: candidate.assignments }
  }
  if (result.status !== "sat") return { status: "inconclusive", reason: result.reason ?? `Z3 returned ${result.status}` }
  if (mode === "witness" && [...encoding.symbols.values()].some((symbol) => !symbol.input))
    return { status: "inconclusive", reason: "counterexample depends on an opaque runtime value" }
  const assignment = new Map([...pins, ...readFloatBindings(result.model ?? "", "")])
  if (evalTerm(all([...known, goal]), assignment) !== true) return { status: "inconclusive", reason: "SMT assignment did not replay with JavaScript number semantics" }
  const values = new Map<string, Value>()
  const labels: string[] = []
  for (const [id, sym] of model.variables) {
    const n = assignment.get(sym.id)
    if (n === undefined) continue
    const value = domains.decode(domains.inputs.get(id)!, n)
    if (value === undefined) return { status: "inconclusive", reason: "SMT returned an unrecognized string tag" }
    values.set(id, value)
    labels.push(sym.label + "=" + describeValue(value))
  }
  if (!replayPredicates(predicates, values)) return { status: "inconclusive", reason: "The decoded path did not replay with ECMAScript values" }
  return { status: "sat", witness: labels.join(", "), assignments: values, ...(result.receipt !== undefined ? { receipt: result.receipt } : {}) }
}

export const trueCondition = TRUE

// A nullable scalar has a disjoint sum of JS domains. Split only the tags.
// The present case still ranges over every possible scalar value.
const choicesFor = (symbol: Atom): readonly Value[] => {
  const { nullable, ...rest } = symbol
  if (!nullable) return [symbol]
  const domain = symbol.domain?.filter((x) => x != null)
  const present: Atom = { ...rest, type: nullable.present, ...(domain ? { domain } : {}) }
  return [present, ...nullable.absent.map(js)]
}

const representative = (value: Value): Value => {
  if (value.kind !== "atom") return value
  if (value.domain?.length) return js(value.domain[0])
  switch (value.type) {
    case "number":
      return js(0)
    case "boolean":
      return js(false)
    case "string":
      return js("")
    case "function":
      return { kind: "api", name: "input function " + value.id }
    case "object":
      return { kind: "heap", type: "object", id: "input object " + value.id }
    default:
      return value
  }
}

export const decideFloatPaths = async (...args: Parameters<typeof decideScalars>): Promise<Decision> => {
  const [rt, opts, rule, facts, goals, mode] = args
  const predicates = [...facts, ...goals]
  const inputs = new Map<string, Atom>()
  for (const c of predicates)
    for (const a of atomLeaves(c.test)) {
      if (a.nullable) inputs.set(a.id, a)
    }
  if (!inputs.size) return decideScalars(...args)
  let branches: ReadonlyMap<string, Value>[] = [new Map()]
  for (const sym of inputs.values()) {
    const variants = choicesFor(sym)
    if (branches.length * variants.length > 128) return { status: "inconclusive", reason: "Nullable path exceeds 128 tag combinations." }
    branches = branches.flatMap((b) => variants.map((v) => new Map(b).set(sym.id, v)))
  }
  let pending: Extract<Decision, { status: "inconclusive" }> | undefined
  let reachable = false
  let proof: EngineReceipt | undefined
  for (const branch of branches) {
    const closed = (c: Choice): Choice => ({ ...c, test: replayValue(c.test, branch) })
    const assumptions = facts.map(closed)
    if (assumptions.some((c) => c.test.kind === "literal" && Boolean(c.test.value) !== c.positive)) continue
    const result = await decideScalars(rt, opts, rule, assumptions, goals.map(closed), mode)
    if (result.status === "inconclusive") {
      pending = result
      continue
    }
    if (result.status === "unsat") {
      if (!result.infeasible) {
        reachable = true
        proof ??= result.receipt
      }
      continue
    }
    const values = new Map(result.assignments)
    const labels = result.witness ? [result.witness] : []
    for (const [id, value] of branch) {
      if (values.has(id)) continue
      const assigned = representative(value)
      values.set(id, assigned)
      labels.push(inputs.get(id)!.label + "=" + describeValue(assigned))
    }
    if (!replayPredicates(predicates, values)) {
      pending = { status: "inconclusive", reason: "A nullable model did not reproduce the source path." }
      continue
    }
    return { ...result, assignments: values, witness: labels.join(", ") }
  }
  return pending ?? { status: "unsat", ...(!reachable ? { infeasible: true } : {}), ...(proof ? { receipt: proof } : {}) }
}
