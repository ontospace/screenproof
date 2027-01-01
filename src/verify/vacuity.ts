// Vacuity checker rejecting contradictory preconditions, (assert false), and zero-assertion queries.

export { checkDafnyVacuity, stripDafnyComments } from "./vacuity-dafny"

/** Result of inspecting an SMT-LIB2 or Dafny verification query for vacuous proofs. */
export interface VacuityReport {
  readonly vacuous: boolean
  readonly assertionCount: number
  readonly reasons: readonly string[]
}

/** Strip SMT-LIB2 `; ...` line comments and double-quoted string contents while preserving layout. */
export const stripSmtCommentsAndStrings = (smt2: string): string => {
  const len = smt2.length
  let out = ""
  let i = 0
  while (i < len) {
    const ch = smt2[i] ?? ""
    if (ch === ";") {
      while (i < len && smt2[i] !== "\n") i += 1
      out += "\n"
      continue
    }
    if (ch === '"') {
      out += '""'
      i += 1
      while (i < len) {
        if (smt2[i] === '"' && i + 1 < len && smt2[i + 1] === '"') {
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

const extractTopLevelForms = (cleaned: string): readonly { readonly start: number; readonly end: number; readonly text: string }[] => {
  const forms: { start: number; end: number; text: string }[] = []
  const len = cleaned.length
  let i = 0
  while (i < len) {
    const ch = cleaned[i] ?? ""
    if (/\s/.test(ch)) {
      i += 1
      continue
    }
    if (ch === "(") {
      const start = i
      let depth = 0
      while (i < len) {
        const c = cleaned[i]
        if (c === "(") depth += 1
        else if (c === ")" && --depth === 0) {
          i += 1
          break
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
  return /^\(assert\s+false\s*\)$/.test(compact) || /^\(assert\s+\(\s*not\s+true\s*\)\s*\)$/.test(compact)
}

const isAssertForm = (formText: string): boolean => /^\(assert(?:\s|\()/.test(formText.trim())

const tokenizeSmtForm = (formText: string): string[] => formText.match(/\|[^|]*\||[^\s()]+/g) ?? []

/**
 * Return true if the SMT-LIB2 script declares at least one symbolic constant or function
 * (`declare-const` / `declare-fun`) referenced directly or via `define-const` / `define-fun`
 * inside at least one `(assert ...)` form.
 */
export const hasFreeSymbolicTerms = (smt2: string): boolean => {
  const cleaned = stripSmtCommentsAndStrings(smt2)
  const forms = extractTopLevelForms(cleaned)
  const symbolic = new Set<string>()
  const defs: { readonly name: string; readonly tokens: readonly string[] }[] = []
  const assertTokens: string[][] = []

  for (const form of forms) {
    const tokens = tokenizeSmtForm(form.text)
    const head = tokens[0]
    if (head === "declare-const" || head === "declare-fun") {
      const name = tokens[1]
      if (name !== undefined && name.length > 0) symbolic.add(name)
    } else if (head === "define-const" || head === "define-fun") {
      const name = tokens[1]
      if (name !== undefined && name.length > 0) defs.push({ name, tokens: tokens.slice(2) })
    } else if (head === "assert") {
      assertTokens.push(tokens.slice(1))
    }
  }

  if (symbolic.size === 0 || assertTokens.length === 0) return false

  let changed = true
  while (changed) {
    changed = false
    for (const def of defs) {
      if (symbolic.has(def.name)) continue
      if (def.tokens.some((tok) => symbolic.has(tok))) {
        symbolic.add(def.name)
        changed = true
      }
    }
  }

  for (const tokens of assertTokens) {
    if (tokens.some((tok) => symbolic.has(tok))) return true
  }
  return false
}

/** Statically detect vacuous SMT-LIB2 queries: zero assertions, literal `(assert false)` / `(assert (not true))`, or zero free symbolic terms. */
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
  if (asserts.length > 0 && !hasFreeSymbolicTerms(smt2)) {
    reasons.push("SMT query contains no free symbolic terms referenced in assertions")
  }
  return { vacuous: reasons.length > 0, assertionCount: asserts.length, reasons }
}

/**
 * Scan top-level SMT-LIB2 S-expression spans `[start, end)` directly from original source,
 * skipping `; ...` comments and `"..."` string literals while preserving exact original slices.
 */
const scanSmtOriginalForms = (smt2: string): readonly { readonly start: number; readonly end: number; readonly text: string }[] => {
  const forms: { start: number; end: number; text: string }[] = []
  const len = smt2.length
  let i = 0
  while (i < len) {
    const ch = smt2[i] ?? ""
    if (/\s/.test(ch)) {
      i += 1
      continue
    }
    if (ch === ";") {
      while (i < len && smt2[i] !== "\n") i += 1
      continue
    }
    if (ch === "(") {
      const start = i
      let depth = 0
      while (i < len) {
        const c = smt2[i] ?? ""
        if (c === ";") {
          while (i < len && smt2[i] !== "\n") i += 1
          continue
        }
        if (c === '"') {
          i += 1
          while (i < len) {
            if (smt2[i] === '"' && i + 1 < len && smt2[i + 1] === '"') {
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
        if (c === "(") depth += 1
        else if (c === ")" && --depth === 0) {
          i += 1
          break
        }
        i += 1
      }
      forms.push({ start, end: i, text: smt2.slice(start, i) })
      continue
    }
    i += 1
  }
  return forms
}

const GOAL_COMMENT_RE = /;\s*(?:@goal|negated\s+goal|goal)\b/i
const NAMED_GOAL_RE = /:named\s+(?:\|[^|]*goal[^|]*\||[^\s()]*goal[^\s()]*)/i
const NEGATED_ASSERT_RE = /^\(\s*assert\s+\(\s*not\b/

const selectGoalAssert = (
  smt2: string,
  forms: readonly { readonly start: number; readonly end: number; readonly text: string }[]
): { readonly start: number; readonly end: number; readonly text: string } | undefined => {
  const assertEntries: { readonly form: (typeof forms)[number]; readonly leading: string }[] = []
  let prevEnd = 0
  for (const f of forms) {
    const leading = smt2.slice(prevEnd, f.start)
    prevEnd = f.end
    if (isAssertForm(f.text)) assertEntries.push({ form: f, leading })
  }
  if (assertEntries.length < 2) return undefined
  const byComment = [...assertEntries].reverse().find((e) => GOAL_COMMENT_RE.test(e.leading))
  if (byComment !== undefined) return byComment.form
  const byName = [...assertEntries].reverse().find((e) => NAMED_GOAL_RE.test(e.form.text))
  if (byName !== undefined) return byName.form
  const byNot = [...assertEntries].reverse().find((e) => NEGATED_ASSERT_RE.test(e.form.text))
  if (byNot !== undefined) return byNot.form
  return assertEntries[assertEntries.length - 1]?.form
}

/**
 * Build a precondition-satisfiability probe by dropping one goal `(assert ...)` form
 * and stripping solver control directives, preserving original string literals verbatim.
 *
 * Goal selection priority (requires at least 2 assertions):
 * 1. An `(assert ...)` immediately preceded by a `; goal`, `; negated goal`, or `; @goal` comment marker.
 * 2. A `:named` assertion whose identifier contains `goal` (case-insensitive).
 * 3. The last top-level `(assert (not ...))` form.
 * 4. Fallback: the final `(assert ...)` form.
 *
 * Limitation: without an explicit comment marker or `:named` goal annotation, queries that
 * place a negated precondition after the goal or use a non-negated goal may drop the wrong
 * assertion. Prefer annotating emitted queries with `; @goal` or `:named`.
 */
export const buildSmtPreconditionProbe = (smt2: string): string | undefined => {
  const forms = scanSmtOriginalForms(smt2)
  const targetAssert = selectGoalAssert(smt2, forms)
  if (targetAssert === undefined) return undefined
  const kept: string[] = []
  for (const f of forms) {
    if (f.start === targetAssert.start) continue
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
