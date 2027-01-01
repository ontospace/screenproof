// Shared QF_LRA layout IR and exact lowering for interval projection, SMT-LIB2, and Dafny.
import type { RuleDiagnostic } from "../../kernel/types"
import { ONE, ZERO, addRat, approximateDecimal, compareRat, decimalRational, mulRat, negateRat, subRat, terminatingDecimal, type Rational } from "./rational"

/** Expressions over real CSS geometry. Numbers denote their round-tripping decimal spelling. */
export type LinearExpr =
  | { readonly kind: "const"; readonly value: number }
  | { readonly kind: "var"; readonly name: string }
  | { readonly kind: "add"; readonly left: LinearExpr; readonly right: LinearExpr }
  | { readonly kind: "sub"; readonly left: LinearExpr; readonly right: LinearExpr }
  | { readonly kind: "scale"; readonly factor: number; readonly expr: LinearExpr }
  | { readonly kind: "mul"; readonly left: LinearExpr; readonly right: LinearExpr }

export type LinearOp = "<=" | "<" | ">=" | ">" | "="

/** Variable declaration with optional inclusive bounds. */
export interface LinearVar {
  readonly name: string
  readonly min?: number
  readonly max?: number
  readonly description?: string
}

export interface LinearConstraint {
  readonly id: string
  readonly op: LinearOp
  readonly lhs: LinearExpr
  readonly rhs: LinearExpr
  readonly description?: string
}

export type LinearObligation =
  | { readonly kind: "atom"; readonly constraint: LinearConstraint }
  | { readonly kind: "or"; readonly id: string; readonly clauses: readonly LinearConstraint[]; readonly description?: string }

/** Constraints define the feasible domain. Obligations must hold throughout it. */
export interface LinearSpec {
  readonly name: string
  readonly logic: "QF_LRA"
  readonly variables: readonly LinearVar[]
  readonly constraints: readonly LinearConstraint[]
  readonly property?: LinearConstraint
  readonly properties?: readonly LinearConstraint[]
  readonly obligations?: readonly LinearObligation[]
}

/** Numeric view of a normalized affine expression. Proof engines use exact coefficients. */
export interface AffineForm {
  readonly constant: number
  readonly coeffs: Readonly<Record<string, number>>
}

export class NonlinearConstraintError extends Error {
  readonly code = "screenproof/layout-nonlinear-constraint"
  readonly detail: string

  constructor(detail: string) {
    super(`Nonlinear constraint rejected (outside QF_LRA): ${detail}`)
    this.name = "NonlinearConstraintError"
    this.detail = detail
  }
}

class LinearSpecInputError extends Error {}
const MAX_AFFINE_MAGNITUDE = 1n << 32_768n

const checkedRational = (value: Rational): Rational => {
  const [numerator, denominator] = value
  if (numerator >= MAX_AFFINE_MAGNITUDE || numerator <= -MAX_AFFINE_MAGNITUDE || denominator >= MAX_AFFINE_MAGNITUDE) {
    throw new LinearSpecInputError("Exact affine expression exceeded its rational size budget")
  }
  return value
}

export const lConst = (value: number): LinearExpr => ({ kind: "const", value })
export const lVar = (name: string): LinearExpr => ({ kind: "var", name })
export const lAdd = (left: LinearExpr, right: LinearExpr): LinearExpr => ({ kind: "add", left, right })
export const lSub = (left: LinearExpr, right: LinearExpr): LinearExpr => ({ kind: "sub", left, right })
export const lScale = (factor: number, expr: LinearExpr): LinearExpr => ({ kind: "scale", factor, expr })

/** Build a product whose normalized operands cannot both depend on variables. */
export const lMul = (left: LinearExpr, right: LinearExpr): LinearExpr => {
  const expr = { kind: "mul", left, right } as const
  normalizeExactExpr(expr)
  return expr
}

export const linearConstraint = (id: string, lhs: LinearExpr, op: LinearOp, rhs: LinearExpr, description?: string): LinearConstraint => ({
  id,
  lhs,
  op,
  rhs,
  ...(description !== undefined ? { description } : {}),
})

export interface ExactAffine {
  readonly constant: Rational
  readonly coeffs: ReadonlyMap<string, Rational>
}

const constant = (value: Rational): ExactAffine => ({ constant: value, coeffs: new Map() })

const addAffine = (a: ExactAffine, b: ExactAffine, subtract: boolean): ExactAffine => {
  const coeffs = new Map(a.coeffs)
  for (const [name, val] of b.coeffs) {
    const next = checkedRational(addRat(coeffs.get(name) ?? ZERO, subtract ? negateRat(val) : val))
    if (next[0] === 0n) coeffs.delete(name)
    else coeffs.set(name, next)
  }
  return { constant: checkedRational(subtract ? subRat(a.constant, b.constant) : addRat(a.constant, b.constant)), coeffs }
}

const scaleAffine = (k: Rational, a: ExactAffine): ExactAffine => {
  if (k[0] === 0n) return constant(ZERO)
  return { constant: checkedRational(mulRat(a.constant, k)), coeffs: new Map([...a.coeffs].map(([name, val]) => [name, checkedRational(mulRat(val, k))])) }
}

const exactNumber = (value: number): Rational => {
  if (!Number.isFinite(value)) throw new LinearSpecInputError(`Non-finite numeric literal ${String(value)}`)
  return decimalRational(value)
}

/** Validate syntax and references before exact arithmetic can cancel any terms. */
export const normalizeExactExpr = (expr: LinearExpr, declared?: ReadonlySet<string>): ExactAffine => {
  let remainingNodes = 8192
  const visit = (node: LinearExpr, depth: number): ExactAffine => {
    remainingNodes -= 1
    if (remainingNodes < 0 || depth > 256) throw new LinearSpecInputError("Linear expression exceeds the lowering budget")
    switch (node?.kind) {
      case "const":
        return constant(exactNumber(node.value))
      case "var":
        if (typeof node.name !== "string" || node.name.length === 0) throw new LinearSpecInputError("Invalid linear variable reference")
        if (declared && !declared.has(node.name)) throw new LinearSpecInputError(`Undeclared variable '${node.name}'`)
        return { constant: ZERO, coeffs: new Map([[node.name, ONE]]) }
      case "add":
      case "sub":
        return addAffine(visit(node.left, depth + 1), visit(node.right, depth + 1), node.kind === "sub")
      case "scale":
        return scaleAffine(exactNumber(node.factor), visit(node.expr, depth + 1))
      case "mul": {
        const lhs = visit(node.left, depth + 1)
        const rhs = visit(node.right, depth + 1)
        if (lhs.coeffs.size === 0) return scaleAffine(lhs.constant, rhs)
        if (rhs.coeffs.size === 0) return scaleAffine(rhs.constant, lhs)
        throw new NonlinearConstraintError(`product multiplies variable terms (${[...lhs.coeffs.keys()].join(", ")}) and (${[...rhs.coeffs.keys()].join(", ")})`)
      }
      default:
        throw new LinearSpecInputError("Unsupported linear expression")
    }
  }
  return visit(expr, 0)
}

export const normalizeLinearExpr = (expr: LinearExpr): { readonly ok: true; readonly form: AffineForm } | { readonly ok: false; readonly reason: string } => {
  try {
    const form = normalizeExactExpr(expr)
    const constant = approximateDecimal(form.constant)
    const coeffs = Object.fromEntries([...form.coeffs].map(([name, coefficient]) => [name, approximateDecimal(coefficient)]))
    if (!Number.isFinite(constant) || Object.values(coeffs).some((coefficient) => !Number.isFinite(coefficient))) {
      return { ok: false, reason: "Exact affine form exceeds the numeric display range" }
    }
    return { ok: true, form: { constant, coeffs } }
  } catch (error) {
    return { ok: false, reason: error instanceof Error ? error.message : String(error) }
  }
}

export interface ExactAtom {
  readonly op: LinearOp
  readonly lhs: ExactAffine
  readonly rhs: ExactAffine
}

interface ExactObligation {
  readonly kind: LinearObligation["kind"]
  readonly id: string
  readonly clauses: readonly ExactAtom[]
}

export interface ExactLinearSpec {
  readonly assumptions: readonly ExactAtom[]
  readonly obligations: readonly ExactObligation[]
  readonly variables: readonly string[]
}

const comparisonOps = new Set<LinearOp>(["<=", "<", ">=", ">", "="])

const lowerAtom = (constraint: LinearConstraint, declared: ReadonlySet<string>): ExactAtom => {
  const { id, lhs, rhs, op } = constraint
  if (!comparisonOps.has(op)) throw new LinearSpecInputError(`Constraint '${id}' has an unsupported comparison operator`)
  try {
    return { op, lhs: normalizeExactExpr(lhs, declared), rhs: normalizeExactExpr(rhs, declared) }
  } catch (error) {
    if (error instanceof NonlinearConstraintError) throw new NonlinearConstraintError(`Constraint '${id}': ${error.detail}`)
    if (error instanceof LinearSpecInputError) throw new LinearSpecInputError(`Constraint '${id}': ${error.message}`)
    throw error
  }
}

const specObligations = (spec: LinearSpec): readonly LinearObligation[] => {
  const atoms: LinearConstraint[] = []
  if (spec.property !== undefined) atoms.push(spec.property)
  atoms.push(...(spec.properties ?? []))
  return [...atoms.map((constraint): LinearObligation => ({ kind: "atom", constraint })), ...(spec.obligations ?? [])]
}

export const lowerLinearSpec = (spec: LinearSpec): ExactLinearSpec => {
  if (spec.logic !== "QF_LRA") throw new LinearSpecInputError("Expected QF_LRA logic")
  const variables = new Set<string>()
  for (const variable of spec.variables) {
    const { name } = variable
    if (typeof name !== "string" || name.length === 0) throw new LinearSpecInputError("Invalid linear variable declaration")
    if (variables.has(name)) throw new LinearSpecInputError(`Duplicate declaration of variable '${name}'`)
    variables.add(name)
  }
  const assumptions: ExactAtom[] = []
  for (const { name, min, max } of spec.variables) {
    const lhs = normalizeExactExpr(lVar(name), variables)
    if (min !== undefined) assumptions.push({ op: ">=", lhs, rhs: constant(exactNumber(min)) })
    if (max !== undefined) assumptions.push({ op: "<=", lhs, rhs: constant(exactNumber(max)) })
  }
  for (const constraint of spec.constraints) assumptions.push(lowerAtom(constraint, variables))
  const obligations = specObligations(spec).map((obligation): ExactObligation => {
    if (obligation.kind === "atom") return { kind: "atom", id: obligation.constraint.id, clauses: [lowerAtom(obligation.constraint, variables)] }
    if (obligation.kind === "or") return { kind: "or", id: obligation.id, clauses: obligation.clauses.map((constraint) => lowerAtom(constraint, variables)) }
    throw new LinearSpecInputError("Unsupported linear proof obligation")
  })
  return { assumptions, obligations, variables: [...variables] }
}

/** Validate the same lowering that every layout engine uses. */
export const validateLinearSpec = (spec: LinearSpec): readonly RuleDiagnostic[] => {
  try {
    lowerLinearSpec(spec)
    return []
  } catch (error) {
    return [
      {
        ruleId: error instanceof NonlinearConstraintError ? error.code : "screenproof/layout-invalid-spec",
        severity: "inconclusive",
        location: spec.name,
        message: error instanceof Error ? error.message : String(error),
        proofLevel: "unverified",
      },
    ]
  }
}

export const sanitizeIdent = (raw: string): string => {
  const cleaned = raw.replaceAll(/[^A-Za-z0-9_]/g, "_")
  return /^[A-Za-z_]/.test(cleaned) ? cleaned : `v_${cleaned}`
}

// Generated identifiers cannot collide with either solver's reserved names or a supplied identifier.
const portableIdentifiers = new Set(["W", "H", "X", "Y", "PAD"])
export const layoutIdentifiers = (variables: readonly string[]): ReadonlyMap<string, string> =>
  new Map(variables.map((name, index) => [name, portableIdentifiers.has(name) ? name : `sp_layout_${index}`]))

const real = (value: Rational, backend: "smt" | "dafny"): string => {
  const positive = value[0] >= 0n ? value : negateRat(value)
  const body = terminatingDecimal(positive)
  if (body === undefined) {
    const [n, d] = positive
    const ratio = backend === "smt" ? `(/ ${n}.0 ${d}.0)` : `(${n}.0 / ${d}.0)`
    if (value[0] >= 0n) return ratio
    return backend === "smt" ? `(- ${ratio})` : `(-${ratio})`
  }
  if (value[0] >= 0n) return body
  return backend === "smt" ? `(- ${body})` : `(-${body})`
}

const emitAffine = (form: ExactAffine, ids: ReadonlyMap<string, string>, backend: "smt" | "dafny"): string => {
  const terms: string[] = []
  if (form.constant[0] !== 0n) terms.push(real(form.constant, backend))
  for (const [name, coefficient] of form.coeffs) {
    const id = ids.get(name)!
    if (compareRat(coefficient, ONE) === 0) terms.push(id)
    else terms.push(backend === "smt" ? `(* ${real(coefficient, backend)} ${id})` : `(${real(coefficient, backend)} * ${id})`)
  }
  if (terms.length === 0) return "0.0"
  if (terms.length === 1) return terms[0]!
  return backend === "smt" ? `(+ ${terms.join(" ")})` : terms.join(" + ")
}

const commentText = (text: string): string =>
  JSON.stringify(text)
    .slice(1, -1)
    .replaceAll(/[()\u0085\u2028\u2029]/g, " ")

const smtQuery = (name: string, lowered: ExactLinearSpec, assumptionsOnly: boolean): string => {
  const ids = layoutIdentifiers(lowered.variables)
  const atom = ({ op, lhs, rhs }: ExactAtom): string => `(${op} ${emitAffine(lhs, ids, "smt")} ${emitAffine(rhs, ids, "smt")})`
  const lines = [`; Screenproof layout constraint spec: ${commentText(name)}`, "(set-logic QF_LRA)"]
  for (const [name, id] of ids) {
    if (name !== id) lines.push(`; ${id} denotes ${commentText(name)}`)
    lines.push(`(declare-const ${id} Real)`)
  }
  for (const assumption of lowered.assumptions) lines.push(`(assert ${atom(assumption)})`)
  if (!assumptionsOnly) {
    const checks = lowered.obligations.map(({ clauses }) => {
      if (clauses.length === 0) return "false"
      if (clauses.length === 1) return atom(clauses[0]!)
      return `(or ${clauses.map(atom).join(" ")})`
    })
    if (checks.length === 1) lines.push(`(assert (not ${checks[0]}))`)
    if (checks.length > 1) lines.push(`(assert (not (and ${checks.join(" ")})))`)
  }
  lines.push("(check-sat)", "(get-model)")
  return `${lines.join("\n")}\n`
}

/** Negated obligations are refutation queries. A separate domain satisfiability check is required. */
export const emitLayoutSmt2 = (spec: LinearSpec): string => smtQuery(spec.name, lowerLinearSpec(spec), false)

/** SAT provides evidence that a proof domain is nonempty. */
export const emitLayoutAssumptionsSmt2 = (spec: LinearSpec): string => smtQuery(spec.name, lowerLinearSpec(spec), true)

/** Emit a native Dafny/Bayleaf lemma with the same assumptions and obligations. */
export const emitLayoutDafny = (spec: LinearSpec): string => {
  const lowered = lowerLinearSpec(spec)
  const ids = layoutIdentifiers(lowered.variables)
  const params = [...ids.values()].map((id) => `${id}: real`).join(", ")
  const atom = ({ op, lhs, rhs }: ExactAtom): string => `${emitAffine(lhs, ids, "dafny")} ${op === "=" ? "==" : op} ${emitAffine(rhs, ids, "dafny")}`
  const requires = lowered.assumptions.map((assumption) => `  requires ${atom(assumption)}`)
  const ensures = lowered.obligations.map(({ clauses }) => {
    if (clauses.length === 0) return "  ensures false"
    if (clauses.length === 1) return `  ensures ${atom(clauses[0]!)}`
    return `  ensures ${clauses.map((clause) => `(${atom(clause)})`).join(" || ")}`
  })
  return [`// Screenproof layout proof spec: ${commentText(spec.name)}`, `lemma Layout_${sanitizeIdent(spec.name)}(${params})`, ...requires, ...ensures, "{", "}", ""].join("\n")
}

export const evaluateExactAffine = (form: ExactAffine, env: ReadonlyMap<string, Rational>): Rational => {
  let total = form.constant
  for (const [name, coefficient] of form.coeffs) {
    const value = env.get(name)
    if (value === undefined) throw new LinearSpecInputError(`Missing assignment for variable '${name}'`)
    total = addRat(total, mulRat(coefficient, value))
  }
  return total
}

const numericEnvironment = (env: Readonly<Record<string, number>>): ReadonlyMap<string, Rational> => new Map(Object.entries(env).map(([name, value]) => [name, exactNumber(value)]))

/** Numeric display of an exactly evaluated affine expression. */
export const evaluateLinearExpr = (expr: LinearExpr, env: Readonly<Record<string, number>>): number =>
  approximateDecimal(evaluateExactAffine(normalizeExactExpr(expr), numericEnvironment(env)))

const compare = (lhs: Rational, op: LinearOp, rhs: Rational, tolerance: Rational): boolean => {
  switch (op) {
    case "<=":
      return compareRat(lhs, addRat(rhs, tolerance)) <= 0
    case "<":
      return compareRat(lhs, subRat(rhs, tolerance)) < 0
    case ">=":
      return compareRat(lhs, subRat(rhs, tolerance)) >= 0
    case ">":
      return compareRat(lhs, addRat(rhs, tolerance)) > 0
    case "=":
      return compareRat(lhs, subRat(rhs, tolerance)) >= 0 && compareRat(lhs, addRat(rhs, tolerance)) <= 0
  }
}

export const satisfiesAtom = (atom: ExactAtom, env: ReadonlyMap<string, Rational>): boolean =>
  compare(evaluateExactAffine(atom.lhs, env), atom.op, evaluateExactAffine(atom.rhs, env), ZERO)

/** Evaluate one constraint at a concrete assignment, exactly unless the caller requests a tolerance. */
export const evaluateLinearConstraint = (c: LinearConstraint, env: Readonly<Record<string, number>>, eps = 0): boolean => {
  const assignment = numericEnvironment(env)
  const atom = lowerAtom(c, new Set(assignment.keys()))
  return compare(evaluateExactAffine(atom.lhs, assignment), atom.op, evaluateExactAffine(atom.rhs, assignment), exactNumber(eps))
}
