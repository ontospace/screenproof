// Exact Fourier–Motzkin projection of affine real constraints, with open endpoints and witness replay.
import { lowerLinearSpec, satisfiesAtom, type ExactAtom, type ExactLinearSpec, type LinearOp, type LinearSpec } from "./constraints"
import { ONE, TWO, ZERO, addRat, compareRat, divRat, formatRat, mulRat, negateRat, parseRat, subRat, type Rational } from "./rational"

type Environment = ReadonlyMap<string, Rational>
export type LinearWitness = Readonly<Record<string, string>>

interface HalfSpace {
  readonly coefficients: ReadonlyMap<string, Rational>
  readonly bound: Rational
  readonly open: boolean
}

type Feasibility =
  | { readonly status: "feasible"; readonly environment: Environment }
  | { readonly status: "infeasible" }
  | { readonly status: "inconclusive"; readonly reason: string }

interface WorkBudget {
  remaining: number
}

const MAX_ROWS = 4096
const MAX_WORK = 250_000
const MAX_BRANCHES = 2048
const MAX_RATIONAL_MAGNITUDE = 1n << 16_384n

class ProjectionLimit extends Error {}

const charge = (budget: WorkBudget, amount: number): void => {
  budget.remaining -= amount
  if (budget.remaining < 0) throw new ProjectionLimit("Exact affine interval projection exceeded its work budget")
}

const assertSize = ([n, d]: Rational): void => {
  if (n >= MAX_RATIONAL_MAGNITUDE || n <= -MAX_RATIONAL_MAGNITUDE || d >= MAX_RATIONAL_MAGNITUDE) {
    throw new ProjectionLimit("Exact affine interval projection exceeded its rational size budget")
  }
}

const halfSpace = (atom: ExactAtom, reverse: boolean, open: boolean): HalfSpace => {
  const [left, right] = reverse ? [atom.rhs, atom.lhs] : [atom.lhs, atom.rhs]
  const coefficients = new Map(left.coeffs)
  for (const [name, coefficient] of right.coeffs) {
    const difference = subRat(coefficients.get(name) ?? ZERO, coefficient)
    if (difference[0] === 0n) coefficients.delete(name)
    else coefficients.set(name, difference)
  }
  return { coefficients, bound: subRat(right.constant, left.constant), open }
}

const inequalities = (atom: ExactAtom, op: LinearOp = atom.op): readonly HalfSpace[] => {
  if (op === "=") return [halfSpace(atom, false, false), halfSpace(atom, true, false)]
  return [halfSpace(atom, op === ">" || op === ">=", op === "<" || op === ">")]
}

const negation: Record<Exclude<LinearOp, "=">, LinearOp> = { "<": ">=", "<=": ">", ">": "<=", ">=": "<" }

const negatedBranches = (clauses: readonly ExactAtom[], budget: WorkBudget): readonly (readonly HalfSpace[])[] => {
  let branches: readonly (readonly HalfSpace[])[] = [[]]
  // A disjunction is false when every clause is false. Negating equality adds
  // two alternatives; other comparisons contribute one half-space.
  for (const clause of clauses) {
    const alternatives = clause.op === "=" ? [halfSpace(clause, false, true), halfSpace(clause, true, true)] : inequalities(clause, negation[clause.op])
    if (branches.length * alternatives.length > MAX_BRANCHES) throw new ProjectionLimit("Negated layout obligation exceeded its branch budget")
    charge(budget, branches.length * alternatives.length)
    branches = branches.flatMap((branch) => alternatives.map((alternative) => [...branch, alternative]))
  }
  return branches
}

const compress = (rows: readonly HalfSpace[], budget: WorkBudget): readonly HalfSpace[] | undefined => {
  const tightest = new Map<string, HalfSpace>()
  for (const row of rows) {
    charge(budget, row.coefficients.size + 1)
    if (row.bound[0] < 0n && row.coefficients.size === 0) return undefined
    if (row.coefficients.size === 0) {
      if (row.bound[0] === 0n && row.open) return undefined
      continue
    }
    const terms = [...row.coefficients].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
    const pivot = terms[0]![1]
    const factor = pivot[0] < 0n ? negateRat(pivot) : pivot
    const coefficients = new Map(terms.map(([name, coefficient]) => [name, divRat(coefficient, factor)]))
    const bound = divRat(row.bound, factor)
    assertSize(bound)
    const key = JSON.stringify(
      [...coefficients].map(([name, coefficient]) => {
        assertSize(coefficient)
        return [name, coefficient[0].toString(), coefficient[1].toString()]
      })
    )
    const prior = tightest.get(key)
    const order = prior === undefined ? -1 : compareRat(bound, prior.bound)
    if (order < 0 || (order === 0 && row.open && !prior!.open)) tightest.set(key, { coefficients, bound, open: row.open })
    if (tightest.size > MAX_ROWS) throw new ProjectionLimit("Exact affine interval projection exceeded its row budget")
  }
  return [...tightest.values()]
}

const chooseVariable = (rows: readonly HalfSpace[], budget: WorkBudget): string | undefined => {
  const counts = new Map<string, { positive: number; negative: number }>()
  for (const row of rows) {
    charge(budget, row.coefficients.size)
    for (const [name, coefficient] of row.coefficients) {
      const count = counts.get(name) ?? { positive: 0, negative: 0 }
      if (coefficient[0] > 0n) count.positive += 1
      else count.negative += 1
      counts.set(name, count)
    }
  }
  let bestCost = Infinity
  let best: string | undefined
  for (const [name, { positive, negative }] of counts) {
    if (positive * negative < bestCost) {
      best = name
      bestCost = positive * negative
    }
  }
  return best
}

const combine = (upper: HalfSpace, lower: HalfSpace, name: string): HalfSpace => {
  // Scale both inequalities by positive factors so that the eliminated coefficient sums to zero.
  const scaleUpper = negateRat(lower.coefficients.get(name)!)
  const scaleLower = upper.coefficients.get(name)!
  const coefficients = new Map<string, Rational>()
  for (const [key, coefficient] of upper.coefficients) {
    if (key !== name) coefficients.set(key, mulRat(coefficient, scaleUpper))
  }
  for (const [key, coefficient] of lower.coefficients) {
    if (key === name) continue
    const value = addRat(coefficients.get(key) ?? ZERO, mulRat(coefficient, scaleLower))
    if (value[0] === 0n) coefficients.delete(key)
    else coefficients.set(key, value)
  }
  return {
    coefficients,
    bound: addRat(mulRat(upper.bound, scaleUpper), mulRat(lower.bound, scaleLower)),
    open: upper.open || lower.open,
  }
}

interface Endpoint {
  readonly value: Rational
  readonly open: boolean
}

const chooseBetween = (lower: Endpoint | undefined, upper: Endpoint | undefined): Rational => {
  if (lower !== undefined && upper !== undefined) return divRat(addRat(lower.value, upper.value), TWO)
  if (lower !== undefined) return lower.open ? addRat(lower.value, ONE) : lower.value
  if (upper !== undefined) return upper.open ? subRat(upper.value, ONE) : upper.value
  return ZERO
}

const reconstruct = (name: string, rows: readonly HalfSpace[], env: Environment): Rational => {
  let lower: Endpoint | undefined
  let upper: Endpoint | undefined
  for (const row of rows) {
    const factor = row.coefficients.get(name)!
    let bound = row.bound
    for (const [other, coefficient] of row.coefficients) {
      if (other !== name) bound = subRat(bound, mulRat(coefficient, env.get(other) ?? ZERO))
    }
    const value = divRat(bound, factor)
    if (factor[0] > 0n) {
      const relation = upper === undefined ? -1 : compareRat(value, upper.value)
      if (relation < 0 || (relation === 0 && row.open)) upper = { value, open: row.open }
    } else {
      const relation = lower === undefined ? 1 : compareRat(value, lower.value)
      if (relation > 0 || (relation === 0 && row.open)) lower = { value, open: row.open }
    }
  }
  return chooseBetween(lower, upper)
}

const satisfiesRows = (rows: readonly HalfSpace[], environment: Environment): boolean =>
  rows.every(({ coefficients, bound, open }) => {
    let sum = ZERO
    for (const [name, coefficient] of coefficients) sum = addRat(sum, mulRat(coefficient, environment.get(name)!))
    const relation = compareRat(sum, bound)
    return relation < 0 || (relation === 0 && !open)
  })

const project = (input: readonly HalfSpace[], variables: readonly string[], budget: WorkBudget): Feasibility => {
  const history: { readonly name: string; readonly rows: readonly HalfSpace[] }[] = []
  let rows = compress(input, budget)
  while (rows !== undefined) {
    const name = chooseVariable(rows, budget)
    if (name === undefined) break
    const upper: HalfSpace[] = []
    const lower: HalfSpace[] = []
    const neutral: HalfSpace[] = []
    for (const row of rows) {
      const coefficient = row.coefficients.get(name)
      if (coefficient === undefined) neutral.push(row)
      else if (coefficient[0] > 0n) upper.push(row)
      else lower.push(row)
    }
    history.push({ name, rows: [...upper, ...lower] })
    if (upper.length * lower.length + neutral.length > MAX_ROWS) throw new ProjectionLimit("Exact affine interval projection exceeded its row budget")
    charge(budget, upper.length * lower.length)
    const projected = [...neutral]
    for (const a of upper) {
      for (const b of lower) projected.push(combine(a, b, name))
    }
    rows = compress(projected, budget)
  }
  if (rows === undefined) return { status: "infeasible" }
  const environment = new Map(variables.map((name) => [name, ZERO]))
  for (const step of history.reverse()) {
    const value = reconstruct(step.name, step.rows, environment)
    assertSize(value)
    environment.set(step.name, value)
  }
  return satisfiesRows(input, environment)
    ? { status: "feasible", environment }
    : { status: "inconclusive", reason: "Projected assignment did not replay against the original inequalities" }
}

const asWitness = (env: Environment): LinearWitness => Object.fromEntries([...env].map(([name, value]) => [name, formatRat(value)]))

export const formatLinearWitness = (witness: LinearWitness): string => {
  const entries = Object.entries(witness)
  if (entries.length === 0) return "Fixed input"
  return entries.map(([key, value]) => `${/^[A-Za-z_][A-Za-z0-9_]*$/.test(key) ? key : JSON.stringify(key)}=${value}`).join(", ")
}

export type LinearAssumptionsResult =
  | { readonly status: "feasible"; readonly witness: LinearWitness }
  | { readonly status: "infeasible" }
  | { readonly status: "inconclusive"; readonly reason: string }

const publicFeasibility = (result: Feasibility): LinearAssumptionsResult => (result.status === "feasible" ? { status: "feasible", witness: asWitness(result.environment) } : result)

const failure = (error: unknown): { readonly status: "inconclusive"; readonly reason: string } => ({
  status: "inconclusive",
  reason: error instanceof Error ? error.message : String(error),
})

/** Establish non-vacuity independently from the refutation query. */
export const checkLinearAssumptions = (spec: LinearSpec): LinearAssumptionsResult => {
  try {
    const model = lowerLinearSpec(spec)
    return publicFeasibility(
      project(
        model.assumptions.flatMap((atom) => inequalities(atom)),
        model.variables,
        { remaining: MAX_WORK }
      )
    )
  } catch (error) {
    return failure(error)
  }
}

type ObligationResult =
  | { readonly id: string; readonly status: "proved" }
  | { readonly id: string; readonly status: "refuted"; readonly witness: LinearWitness }
  | { readonly id: string; readonly status: "inconclusive"; readonly reason: string }

export interface ExactLayoutResult {
  readonly assumptions: LinearAssumptionsResult
  readonly checks: readonly ObligationResult[]
}

export const checkExactLayout = (model: ExactLinearSpec): ExactLayoutResult => {
  const domain = model.assumptions.flatMap((atom) => inequalities(atom))
  const budget = { remaining: MAX_WORK }
  let assumptions: LinearAssumptionsResult
  try {
    assumptions = publicFeasibility(project(domain, model.variables, budget))
  } catch (error) {
    assumptions = failure(error)
  }
  if (assumptions.status !== "feasible") return { assumptions, checks: [] }
  const checks = model.obligations.map(({ id, clauses }): ObligationResult => {
    try {
      let uncertain: string | undefined
      for (const branch of negatedBranches(clauses, budget)) {
        const finding = project([...domain, ...branch], model.variables, budget)
        if (finding.status === "inconclusive") uncertain = finding.reason
        if (finding.status !== "feasible") continue
        if (!model.assumptions.every((atom) => satisfiesAtom(atom, finding.environment)) || clauses.some((atom) => satisfiesAtom(atom, finding.environment))) {
          uncertain = "Projected assignment did not replay against the original layout obligation"
          continue
        }
        return { id, status: "refuted", witness: asWitness(finding.environment) }
      }
      return uncertain === undefined ? { id, status: "proved" } : { id, status: "inconclusive", reason: uncertain }
    } catch (error) {
      return { id, ...failure(error) }
    }
  })
  return { assumptions, checks }
}

/** Exact witness replay. Values are decimal strings or integer fractions. */
export const replayLinearWitness = (spec: LinearSpec, witness: LinearWitness): { readonly feasible: boolean; readonly violated: readonly string[] } => {
  const model = lowerLinearSpec(spec)
  const environment = new Map<string, Rational>()
  for (const name of model.variables) {
    const value = Object.hasOwn(witness, name) ? parseRat(witness[name]!) : undefined
    if (value === undefined) return { feasible: false, violated: [] }
    environment.set(name, value)
  }
  if (!model.assumptions.every((atom) => satisfiesAtom(atom, environment))) return { feasible: false, violated: [] }
  const violated = model.obligations.filter(({ clauses }) => !clauses.some((clause) => satisfiesAtom(clause, environment))).map(({ id }) => id)
  return { feasible: true, violated }
}
