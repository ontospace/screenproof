// lemmascript-exempt(io-adapter): Declarative 2-safety non-interference spec and SMT-LIB2 / Dafny self-composition emitter.
import type { RuleDiagnostic } from "../../kernel/types"

/** Security classification of a field in a 2-safety non-interference specification. */
export type FieldLabel = "public" | "secret"

/** One typed variable participating in a ViewIR non-interference model. */
export interface NonInterferenceField {
  readonly name: string
  readonly sort: "Int" | "Bool" | "Real"
  readonly label: FieldLabel
}

/** One declarative public view projection rule (`viewField = expr`). */
export interface ViewOutputBinding {
  readonly name: string
  readonly sort: "Int" | "Bool" | "Real"
  /** SMT-LIB2 expression referencing `fields` (e.g. `(+ public_count 0)` or `(ite secret_flag 1 0)`). */
  readonly smtExpr: string
  /** Optional Dafny expression referencing `fields`. */
  readonly dafnyExpr?: string
  /** Concrete evaluator for fast pair testing without an external solver. */
  readonly eval?: (state: Readonly<Record<string, number | boolean>>) => number | boolean
}

/** Declarative 2-safety non-interference spec: `agreeOnPublic ==> samePublicView`. */
export interface NonInterferenceSpec {
  readonly name: string
  readonly fields: readonly NonInterferenceField[]
  readonly publicOutputs: readonly ViewOutputBinding[]
}

const sanitizeIdent = (raw: string): string => {
  const cleaned = raw.replaceAll(/[^A-Za-z0-9_]/g, "_")
  return /^[A-Za-z_]/.test(cleaned) ? cleaned : `v_${cleaned}`
}

const renameExprCopy = (expr: string, fields: readonly NonInterferenceField[], suffix: string): string => {
  if (fields.length === 0) return expr
  const map = new Map<string, string>()
  const names: string[] = []
  for (const f of fields) {
    if (!map.has(f.name)) {
      map.set(f.name, `${sanitizeIdent(f.name)}${suffix}`)
      names.push(f.name)
    }
  }
  names.sort((a, b) => b.length - a.length)
  const alt = names.map((n) => n.replaceAll(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|")
  return expr.replace(new RegExp(`\\b(?:${alt})\\b`, "g"), (match) => map.get(match) ?? match)
}

/**
 * Emit a self-composed SMT-LIB2 query checking `agreeOnPublic(s1, s2) ==> samePublicView(s1, s2)`.
 * Asserts `agreeOnPublic` AND `(not samePublicView)`: `unsat` proves zero secret leakage to public outputs.
 */
export const emitNonInterferenceSmt2 = (spec: NonInterferenceSpec): string => {
  const lines: string[] = [`; Screenproof 2-safety non-interference self-composition: ${spec.name}`, "(set-logic ALL)"]
  for (const suffix of ["_1", "_2"]) {
    for (const f of spec.fields) {
      lines.push(`(declare-const ${sanitizeIdent(f.name)}${suffix} ${f.sort})`)
    }
  }
  const pubFields = spec.fields.filter((f) => f.label === "public")
  for (const f of pubFields) {
    const id = sanitizeIdent(f.name)
    lines.push(`(assert (= ${id}_1 ${id}_2)) ; agreeOnPublic`)
  }
  for (const out of spec.publicOutputs) {
    const id = sanitizeIdent(out.name)
    lines.push(`(declare-const out_${id}_1 ${out.sort})`)
    lines.push(`(declare-const out_${id}_2 ${out.sort})`)
    lines.push(`(assert (= out_${id}_1 ${renameExprCopy(out.smtExpr, spec.fields, "_1")}))`)
    lines.push(`(assert (= out_${id}_2 ${renameExprCopy(out.smtExpr, spec.fields, "_2")}))`)
  }
  if (spec.publicOutputs.length > 0) {
    const diffs = spec.publicOutputs.map((out) => `(not (= out_${sanitizeIdent(out.name)}_1 out_${sanitizeIdent(out.name)}_2))`)
    lines.push(diffs.length === 1 ? `(assert ${diffs[0]!})` : `(assert (or ${diffs.join(" ")}))`)
  } else {
    lines.push("(assert false)")
  }
  lines.push("(check-sat)", "(get-model)")
  return `${lines.join("\n")}\n`
}

const dafnySort = (sort: "Int" | "Bool" | "Real"): string => {
  if (sort === "Int") return "int"
  if (sort === "Bool") return "bool"
  return "real"
}

/** Emit a Dafny/Bayleaf 2-safety relational lemma (`agreeOnPublic ==> samePublicView`). */
export const emitNonInterferenceDafny = (spec: NonInterferenceSpec): string => {
  const modName = sanitizeIdent(spec.name)
  const params = spec.fields.flatMap((f) => {
    const id = sanitizeIdent(f.name)
    const s = dafnySort(f.sort)
    return [`${id}_1: ${s}`, `${id}_2: ${s}`]
  })
  const pubFields = spec.fields.filter((f) => f.label === "public")
  const requires = pubFields.map((f) => `  requires ${sanitizeIdent(f.name)}_1 == ${sanitizeIdent(f.name)}_2`)
  const ensures = spec.publicOutputs.map((out) => {
    const base = out.dafnyExpr ?? out.smtExpr
    return `  ensures (${renameExprCopy(base, spec.fields, "_1")}) == (${renameExprCopy(base, spec.fields, "_2")})`
  })
  return [
    `// Screenproof 2-safety non-interference: ${spec.name}`,
    `lemma NonInterference_${modName}(${params.join(", ")})`,
    ...requires,
    ...(ensures.length > 0 ? ensures : ["  ensures true"]),
    "{",
    "}",
    "",
  ].join("\n")
}

/** Evaluate concrete state pairs for 2-safety non-interference leaks. */
export const checkNonInterferenceConcrete = (
  spec: NonInterferenceSpec,
  pairs: readonly (readonly [Readonly<Record<string, number | boolean>>, Readonly<Record<string, number | boolean>>])[]
): { readonly ok: boolean; readonly smt2: string; readonly dafny: string; readonly diagnostics: readonly RuleDiagnostic[] } => {
  const diagnostics: RuleDiagnostic[] = []
  const pubFields = spec.fields.filter((f) => f.label === "public")

  for (let i = 0; i < pairs.length; i += 1) {
    const [s1, s2] = pairs[i]!
    const agree = pubFields.every((f) => s1[f.name] === s2[f.name])
    if (!agree) continue
    for (const out of spec.publicOutputs) {
      if (out.eval === undefined) continue
      const v1 = out.eval(s1)
      const v2 = out.eval(s2)
      if (v1 !== v2) {
        diagnostics.push({
          ruleId: "screenproof/view-non-interference-leak",
          severity: "error",
          location: `${spec.name}:${out.name}#pair${i}`,
          message: `Public output '${out.name}' differs (${String(v1)} vs ${String(v2)}) across two states agreeing on public fields.`,
          proofLevel: "smt-proved",
          counterexample: `pair=${i}`,
        })
      }
    }
  }

  return { ok: diagnostics.length === 0, smt2: emitNonInterferenceSmt2(spec), dafny: emitNonInterferenceDafny(spec), diagnostics }
}
