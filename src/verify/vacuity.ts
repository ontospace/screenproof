// lemmascript-exempt(io-adapter): Vacuity checker rejecting contradictory preconditions, (assert false), and zero-assertion queries.

/** Result of inspecting an SMT-LIB2 or Dafny verification query for vacuous proofs. */
export interface VacuityReport {
  readonly vacuous: boolean
  readonly assertionCount: number
  readonly reasons: readonly string[]
}

/** Strip SMT-LIB2 `; ...` line comments and double-quoted string contents while preserving layout. */
export const stripSmtCommentsAndStrings = (smt2: string): string => {
  let out = ""
  let i = 0
  while (i < smt2.length) {
    const ch = smt2[i]!
    if (ch === ";") {
      while (i < smt2.length && smt2[i] !== "\n") i += 1
      out += "\n"
      continue
    }
    if (ch === '"') {
      out += '""'
      i += 1
      while (i < smt2.length) {
        if (smt2[i] === '"' && smt2[i + 1] === '"') {
          i += 2
          continue
        }
        if (smt2[i] === '"') {
          i += 1
          break
        }
        i += 1
      }
      continue
    }
    out += ch
    i += 1
  }
  return out
}

/** Extract top-level SMT-LIB2 S-expression spans `[start, end)` from comment-free source. */
const extractTopLevelForms = (cleaned: string): readonly { readonly start: number; readonly end: number; readonly text: string }[] => {
  const forms: { start: number; end: number; text: string }[] = []
  let i = 0
  while (i < cleaned.length) {
    const ch = cleaned[i]!
    if (/\s/.test(ch)) {
      i += 1
      continue
    }
    if (ch === "(") {
      const start = i
      let depth = 0
      while (i < cleaned.length) {
        if (cleaned[i] === "(") depth += 1
        else if (cleaned[i] === ")") {
          depth -= 1
          if (depth === 0) {
            i += 1
            break
          }
        }
        i += 1
      }
      forms.push({ start, end: i, text: cleaned.slice(start, i) })
      continue
    }
    i += 1
  }
  return forms
}

const isFalseAssertionForm = (formText: string): boolean => {
  const compact = formText.replaceAll(/\s+/g, " ").trim()
  if (/^\(assert\s+false\s*\)$/.test(compact)) return true
  if (/^\(assert\s+\(\s*not\s+true\s*\)\s*\)$/.test(compact)) return true
  return false
}

const isAssertForm = (formText: string): boolean => /^\(assert(?:\s|\()/.test(formText.trim())

/** Statically detect vacuous SMT-LIB2 queries: zero assertions or literal `(assert false)` / `(assert (not true))`. */
export const checkSmtVacuity = (smt2: string): VacuityReport => {
  const cleaned = stripSmtCommentsAndStrings(smt2)
  const forms = extractTopLevelForms(cleaned)
  const asserts = forms.filter((f) => isAssertForm(f.text))
  const reasons: string[] = []
  if (asserts.length === 0) {
    reasons.push("SMT query contains zero assertions")
  }
  for (const a of asserts) {
    if (isFalseAssertionForm(a.text)) {
      reasons.push(`SMT query contains vacuous contradiction: ${a.text.replaceAll(/\s+/g, " ").trim()}`)
      break
    }
  }
  return { vacuous: reasons.length > 0, assertionCount: asserts.length, reasons }
}

/**
 * Build a precondition-satisfiability probe by dropping the final `(assert ...)` (assumed to be the negated goal)
 * and stripping `(get-model)` / `(get-unsat-core)` directives.
 */
export const buildSmtPreconditionProbe = (smt2: string): string | undefined => {
  const cleaned = stripSmtCommentsAndStrings(smt2)
  const forms = extractTopLevelForms(cleaned)
  const assertForms = forms.filter((f) => isAssertForm(f.text))
  if (assertForms.length < 2) return undefined
  const lastAssert = assertForms[assertForms.length - 1]!
  const kept: string[] = []
  for (const f of forms) {
    if (f.start === lastAssert.start) continue
    if (/^\(\s*(?:check-sat|get-model|get-value|get-unsat-core|exit)\b/.test(f.text)) continue
    kept.push(f.text)
  }
  kept.push("(check-sat)")
  return `${kept.join("\n")}\n`
}

/**
 * Run a semantic vacuity check on an SMT-LIB2 refutation query using the caller's raw solver function.
 * Flags queries whose preconditions alone are `unsat`.
 */
export const checkSmtPreconditionsSatisfiable = async (
  smt2: string,
  solveRaw: (probeSmt2: string) => Promise<"sat" | "unsat" | "unknown" | "timeout" | "unavailable">
): Promise<VacuityReport> => {
  const staticCheck = checkSmtVacuity(smt2)
  if (staticCheck.vacuous) return staticCheck
  const probe = buildSmtPreconditionProbe(smt2)
  if (probe === undefined) return staticCheck
  const res = await solveRaw(probe)
  if (res === "unsat") {
    return {
      vacuous: true,
      assertionCount: staticCheck.assertionCount,
      reasons: ["contradictory preconditions: assumptions alone are unsat"],
    }
  }
  return staticCheck
}

/** Strip Dafny line and block comments while keeping newlines. */
export const stripDafnyComments = (dfy: string): string => {
  let out = ""
  let i = 0
  while (i < dfy.length) {
    if (dfy[i] === "/" && dfy[i + 1] === "/") {
      while (i < dfy.length && dfy[i] !== "\n") i += 1
      continue
    }
    if (dfy[i] === "/" && dfy[i + 1] === "*") {
      i += 2
      while (i < dfy.length && !(dfy[i] === "*" && dfy[i + 1] === "/")) {
        if (dfy[i] === "\n") out += "\n"
        i += 1
      }
      i += 2
      continue
    }
    if (dfy[i] === '"') {
      out += '""'
      i += 1
      while (i < dfy.length) {
        if (dfy[i] === "\\") {
          i += 2
          continue
        }
        if (dfy[i] === '"') {
          i += 1
          break
        }
        i += 1
      }
      continue
    }
    out += dfy[i]
    i += 1
  }
  return out
}

/** Statically detect vacuous Dafny files: zero obligations, `requires false`, `assert false`, or `ensures true`-only. */
export const checkDafnyVacuity = (dfy: string): VacuityReport => {
  const cleaned = stripDafnyComments(dfy)
  const ensuresMatches = [...cleaned.matchAll(/\bensures\s+([^;\n{]+)/g)]
  const assertMatches = [...cleaned.matchAll(/\bassert\s+([^;\n{]+)/g)]
  const requiresMatches = [...cleaned.matchAll(/\brequires\s+([^;\n{]+)/g)]
  const totalObligations = ensuresMatches.length + assertMatches.length
  const reasons: string[] = []

  if (totalObligations === 0) {
    reasons.push("Dafny program contains zero ensures/assert obligations")
  }
  for (const m of requiresMatches) {
    const expr = (m[1] ?? "").replaceAll(/\s+/g, " ").trim()
    if (expr === "false" || expr === "!true" || expr === "(false)") {
      reasons.push(`Dafny precondition is vacuously false: requires ${expr}`)
      break
    }
  }
  for (const m of assertMatches) {
    const expr = (m[1] ?? "").replaceAll(/\s+/g, " ").trim()
    if (expr === "false" || expr === "!true" || expr === "(false)") {
      reasons.push(`Dafny assertion is literal false: assert ${expr}`)
      break
    }
  }
  if (ensuresMatches.length > 0 && assertMatches.length === 0) {
    const allTrue = ensuresMatches.every((m) => {
      const expr = (m[1] ?? "").replaceAll(/\s+/g, " ").trim()
      return expr === "true" || expr === "(true)"
    })
    if (allTrue) {
      reasons.push("Dafny postconditions are trivially true")
    }
  }
  return { vacuous: reasons.length > 0, assertionCount: totalObligations, reasons }
}
