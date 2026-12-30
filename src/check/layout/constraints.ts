// lemmascript-exempt(io-adapter): Shared QF_LRA LinearConstraint IR with nonlinear rejection and SMT-LIB2 / Dafny emitters.
import type { RuleDiagnostic } from "../../kernel/types"
import { computeDigest, mintEngineReceipt } from "../../receipt"
import type { EngineReceipt } from "../../receipt"

/** Expression node in the shared layout constraint IR. Nonlinear `mul` of two variables is rejected. */
export type LinearExpr =
  | { readonly kind: "const"; readonly value: number }
  | { readonly kind: "var"; readonly name: string }
  | { readonly kind: "add"; readonly left: LinearExpr; readonly right: LinearExpr }
  | { readonly kind: "sub"; readonly left: LinearExpr; readonly right: LinearExpr }
  | { readonly kind: "scale"; readonly factor: number; readonly expr: LinearExpr }
  | { readonly kind: "mul"; readonly left: LinearExpr; readonly right: LinearExpr }

/** Comparison operator permitted in `QF_LRA`. */
export type LinearOp = "<=" | "<" | ">=" | ">" | "="

/** Variable declaration with optional inclusive bounds. */
export interface LinearVar {
  readonly name: string
  readonly min?: number
  readonly max?: number
  readonly description?: string
}

/** One linear constraint or proof obligation. */
export interface LinearConstraint {
  readonly id: string
  readonly op: LinearOp
  readonly lhs: LinearExpr
  readonly rhs: LinearExpr
  readonly description?: string
}

/** Complete `QF_LRA` layout specification consumable by both `z3` and `bayleaf`. */
export interface LinearSpec {
  readonly name: string
  readonly logic: "QF_LRA"
  readonly variables: readonly LinearVar[]
  readonly constraints: readonly LinearConstraint[]
  readonly property?: LinearConstraint
}

/** Canonical affine form: `constant + sum(coeff[v] * v)`. */
export interface AffineForm {
  readonly constant: number
  readonly coeffs: Readonly<Record<string, number>>
}

/** Diagnostic error returned when an expression leaves `QF_LRA` (e.g., `W * S`). */
export class NonlinearConstraintError extends Error {
  readonly code = "screenproof/layout-nonlinear-constraint"
  readonly detail: string

  constructor(detail: string) {
    super(`Nonlinear constraint rejected (outside QF_LRA): ${detail}`)
    this.name = "NonlinearConstraintError"
    this.detail = detail
  }
}

/** Build a constant linear expression. */
export const lConst = (value: number): LinearExpr => ({ kind: "const", value })

/** Build a variable linear expression. */
export const lVar = (name: string): LinearExpr => ({ kind: "var", name })

/** Build a sum expression. */
export const lAdd = (left: LinearExpr, right: LinearExpr): LinearExpr => ({ kind: "add", left, right })

/** Build a difference expression. */
export const lSub = (left: LinearExpr, right: LinearExpr): LinearExpr => ({ kind: "sub", left, right })

/** Build a constant-scaled expression. */
export const lScale = (factor: number, expr: LinearExpr): LinearExpr => ({ kind: "scale", factor, expr })

/** Build a product expression (validated strictly inside `QF_LRA`: at least one operand must be constant). */
export const lMul = (left: LinearExpr, right: LinearExpr): LinearExpr => {
  const res = normalizeLinearExpr({ kind: "mul", left, right })
  if (!res.ok) throw new NonlinearConstraintError(res.reason)
  return { kind: "mul", left, right }
}

/** Build a constraint object. */
export const linearConstraint = (id: string, lhs: LinearExpr, op: LinearOp, rhs: LinearExpr, description?: string): LinearConstraint => ({
  id,
  lhs,
  op,
  rhs,
  ...(description !== undefined ? { description } : {}),
})

const hasVars = (form: AffineForm): boolean => Object.values(form.coeffs).some((c) => Math.abs(c) > 0)

const formatAffineSummary = (form: AffineForm): string => {
  const terms: string[] = []
  if (form.constant !== 0 || Object.keys(form.coeffs).length === 0) terms.push(String(form.constant))
  for (const [name, coeff] of Object.entries(form.coeffs)) {
    if (coeff === 0) continue
    terms.push(coeff === 1 ? name : `${coeff}*${name}`)
  }
  return terms.join(" + ")
}

const addAffine = (a: AffineForm, b: AffineForm, sign: 1 | -1): AffineForm => {
  const coeffs: Record<string, number> = { ...a.coeffs }
  for (const [name, val] of Object.entries(b.coeffs)) {
    const next = (coeffs[name] ?? 0) + sign * val
    if (Math.abs(next) === 0) delete coeffs[name]
    else coeffs[name] = next
  }
  return { constant: a.constant + sign * b.constant, coeffs }
}

const scaleAffine = (k: number, a: AffineForm): AffineForm => {
  if (k === 0) return { constant: 0, coeffs: {} }
  const coeffs: Record<string, number> = {}
  for (const [name, val] of Object.entries(a.coeffs)) {
    const next = val * k
    if (Math.abs(next) > 0) coeffs[name] = next
  }
  return { constant: a.constant * k, coeffs }
}

/**
 * Normalize a `LinearExpr` to affine form.
 * Explicitly rejects nonlinear terms (such as `W * S` where both sides depend on variables) so the IR stays in `QF_LRA`.
 */
export const normalizeLinearExpr = (expr: LinearExpr): { readonly ok: true; readonly form: AffineForm } | { readonly ok: false; readonly reason: string } => {
  switch (expr.kind) {
    case "const":
      if (!Number.isFinite(expr.value)) return { ok: false, reason: `non-finite constant ${String(expr.value)}` }
      return { ok: true, form: { constant: expr.value, coeffs: {} } }
    case "var":
      return { ok: true, form: { constant: 0, coeffs: { [expr.name]: 1 } } }
    case "add": {
      const l = normalizeLinearExpr(expr.left)
      if (!l.ok) return l
      const r = normalizeLinearExpr(expr.right)
      if (!r.ok) return r
      return { ok: true, form: addAffine(l.form, r.form, 1) }
    }
    case "sub": {
      const l = normalizeLinearExpr(expr.left)
      if (!l.ok) return l
      const r = normalizeLinearExpr(expr.right)
      if (!r.ok) return r
      return { ok: true, form: addAffine(l.form, r.form, -1) }
    }
    case "scale": {
      if (!Number.isFinite(expr.factor)) return { ok: false, reason: `non-finite scale factor ${String(expr.factor)}` }
      const inner = normalizeLinearExpr(expr.expr)
      if (!inner.ok) return inner
      return { ok: true, form: scaleAffine(expr.factor, inner.form) }
    }
    case "mul": {
      const l = normalizeLinearExpr(expr.left)
      if (!l.ok) return l
      const r = normalizeLinearExpr(expr.right)
      if (!r.ok) return r
      if (hasVars(l.form) && hasVars(r.form)) {
        return { ok: false, reason: `product (${formatAffineSummary(l.form)}) * (${formatAffineSummary(r.form)}) multiplies two variables` }
      }
      if (!hasVars(l.form)) return { ok: true, form: scaleAffine(l.form.constant, r.form) }
      return { ok: true, form: scaleAffine(r.form.constant, l.form) }
    }
  }
}

/** Validate every constraint and property in a `LinearSpec` against `QF_LRA`. */
export const validateLinearSpec = (spec: LinearSpec): readonly RuleDiagnostic[] => {
  const diagnostics: RuleDiagnostic[] = []
  const items = spec.property !== undefined ? [...spec.constraints, spec.property] : spec.constraints
  for (const c of items) {
    const l = normalizeLinearExpr(c.lhs)
    if (!l.ok) {
      diagnostics.push({
        ruleId: "screenproof/layout-nonlinear-constraint",
        severity: "error",
        location: `${spec.name}:${c.id}`,
        message: `Constraint '${c.id}' lhs rejected (must stay in QF_LRA): ${l.reason}`,
        proofLevel: "smt-proved",
      })
    }
    const r = normalizeLinearExpr(c.rhs)
    if (!r.ok) {
      diagnostics.push({
        ruleId: "screenproof/layout-nonlinear-constraint",
        severity: "error",
        location: `${spec.name}:${c.id}`,
        message: `Constraint '${c.id}' rhs rejected (must stay in QF_LRA): ${r.reason}`,
        proofLevel: "smt-proved",
      })
    }
  }
  return diagnostics
}

const formatRealSmt2 = (n: number): string => {
  if (n < 0) return `(- ${formatRealSmt2(-n)})`
  return Number.isInteger(n) ? `${n}.0` : String(n)
}

const formatRealDafny = (n: number): string => {
  if (n < 0) return `(${formatRealDafny(-n)} * -1.0)`
  return Number.isInteger(n) ? `${n}.0` : String(n)
}

const sanitizeIdent = (raw: string): string => {
  const cleaned = raw.replaceAll(/[^A-Za-z0-9_]/g, "_")
  return /^[A-Za-z_]/.test(cleaned) ? cleaned : `v_${cleaned}`
}

const affineToSmt2 = (form: AffineForm): string => {
  const terms: string[] = []
  if (form.constant !== 0) terms.push(formatRealSmt2(form.constant))
  for (const [name, coeff] of Object.entries(form.coeffs)) {
    const id = sanitizeIdent(name)
    terms.push(coeff === 1 ? id : `(* ${formatRealSmt2(coeff)} ${id})`)
  }
  if (terms.length === 0) return "0.0"
  if (terms.length === 1) return terms[0]!
  return `(+ ${terms.join(" ")})`
}

const affineToDafny = (form: AffineForm): string => {
  const terms: string[] = []
  if (form.constant !== 0) terms.push(formatRealDafny(form.constant))
  for (const [name, coeff] of Object.entries(form.coeffs)) {
    const id = sanitizeIdent(name)
    terms.push(coeff === 1 ? id : `(${formatRealDafny(coeff)} * ${id})`)
  }
  if (terms.length === 0) return "0.0"
  return terms.join(" + ")
}

const dafnyOp = (op: LinearOp): string => (op === "=" ? "==" : op)

const assertLinear = (specName: string, c: LinearConstraint): { readonly lhs: AffineForm; readonly rhs: AffineForm } => {
  const l = normalizeLinearExpr(c.lhs)
  if (!l.ok) throw new NonlinearConstraintError(`${specName}:${c.id} lhs: ${l.reason}`)
  const r = normalizeLinearExpr(c.rhs)
  if (!r.ok) throw new NonlinearConstraintError(`${specName}:${c.id} rhs: ${r.reason}`)
  return { lhs: l.form, rhs: r.form }
}

/**
 * Emit a standalone SMT-LIB2 `QF_LRA` script for `z3`.
 * When `spec.property` is present, its negation is asserted so `unsat` proves the property holds for all variable assignments.
 */
export const emitLayoutSmt2 = (spec: LinearSpec): string => {
  const lines: string[] = [`; Screenproof layout constraint spec: ${spec.name}`, "(set-logic QF_LRA)"]
  for (const v of spec.variables) {
    const id = sanitizeIdent(v.name)
    lines.push(`(declare-const ${id} Real)`)
    if (v.min !== undefined) lines.push(`(assert (>= ${id} ${formatRealSmt2(v.min)}))`)
    if (v.max !== undefined) lines.push(`(assert (<= ${id} ${formatRealSmt2(v.max)}))`)
  }
  for (const c of spec.constraints) {
    const { lhs, rhs } = assertLinear(spec.name, c)
    lines.push(`; ${c.id}${c.description ? `: ${c.description}` : ""}`)
    lines.push(`(assert (${c.op} ${affineToSmt2(lhs)} ${affineToSmt2(rhs)}))`)
  }
  if (spec.property !== undefined) {
    const { lhs, rhs } = assertLinear(spec.name, spec.property)
    lines.push(`; Refutation query for property ${spec.property.id}`)
    lines.push(`(assert (not (${spec.property.op} ${affineToSmt2(lhs)} ${affineToSmt2(rhs)})))`)
  }
  lines.push("(check-sat)", "(get-model)")
  return `${lines.join("\n")}\n`
}

/** Emit a native Dafny/Bayleaf lemma verifying the same `QF_LRA` layout specification. */
export const emitLayoutDafny = (spec: LinearSpec): string => {
  const modName = sanitizeIdent(spec.name)
  const params = spec.variables.map((v) => `${sanitizeIdent(v.name)}: real`).join(", ")
  const requires: string[] = []
  for (const v of spec.variables) {
    const id = sanitizeIdent(v.name)
    if (v.min !== undefined) requires.push(`  requires ${id} >= ${formatRealDafny(v.min)}`)
    if (v.max !== undefined) requires.push(`  requires ${id} <= ${formatRealDafny(v.max)}`)
  }
  for (const c of spec.constraints) {
    const { lhs, rhs } = assertLinear(spec.name, c)
    requires.push(`  requires ${affineToDafny(lhs)} ${dafnyOp(c.op)} ${affineToDafny(rhs)}`)
  }
  const ensures =
    spec.property !== undefined
      ? (() => {
          const { lhs, rhs } = assertLinear(spec.name, spec.property)
          return `  ensures ${affineToDafny(lhs)} ${dafnyOp(spec.property.op)} ${affineToDafny(rhs)}`
        })()
      : "  ensures true"
  return [`// Screenproof layout proof spec: ${spec.name}`, `lemma Layout_${modName}(${params})`, ...requires, ensures, "{", "}", ""].join("\n")
}

/** Evaluate a linear expression at a concrete variable assignment. */
export const evaluateLinearExpr = (expr: LinearExpr, env: Readonly<Record<string, number>>): number => {
  const res = normalizeLinearExpr(expr)
  if (!res.ok) throw new NonlinearConstraintError(res.reason)
  let total = res.form.constant
  for (const [name, coeff] of Object.entries(res.form.coeffs)) {
    const v = env[name]
    if (v === undefined) throw new Error(`Missing variable '${name}' in linear evaluation environment`)
    total += coeff * v
  }
  return total
}

/** Evaluate one constraint at a concrete variable assignment (with tiny floating-point tolerance). */
export const evaluateLinearConstraint = (c: LinearConstraint, env: Readonly<Record<string, number>>, eps = 1e-9): boolean => {
  const lhs = evaluateLinearExpr(c.lhs, env)
  const rhs = evaluateLinearExpr(c.rhs, env)
  switch (c.op) {
    case "<=":
      return lhs <= rhs + eps
    case "<":
      return lhs < rhs - eps
    case ">=":
      return lhs >= rhs - eps
    case ">":
      return lhs > rhs + eps
    case "=":
      return Math.abs(lhs - rhs) <= eps
  }
}

/** Mint an interval receipt for a concrete linear/interval check result. */
export const mintLayoutIntervalReceipt = (ruleId: string, label: string, ok: boolean, assertionCount: number): EngineReceipt =>
  mintEngineReceipt({
    ruleId,
    engine: "interval",
    status: ok && assertionCount > 0 ? "proved" : "inconclusive",
    queryDigest: computeDigest(`${ruleId}:${label}:${assertionCount}`),
    assertionCount,
  })
