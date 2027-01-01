// Vacuity checker rejecting contradictory preconditions, (assert false), and zero-assertion queries.

import { parseSmtScript, type SmtForm, type SmtScript } from "./smt-forms"

export { checkDafnyVacuity, stripDafnyComments } from "./vacuity-dafny"

/** Result of inspecting an SMT-LIB2 or Dafny verification query for vacuous proofs. */
export interface VacuityReport {
  readonly vacuous: boolean
  readonly assertionCount: number
  readonly reasons: readonly string[]
  /** A solver that could not decide feasibility cannot discharge a proof. */
  readonly inconclusive?: "unknown" | "timeout" | "unavailable"
}

/** Strip SMT-LIB2 `; ...` line comments and double-quoted string contents while preserving layout. */
export const stripSmtCommentsAndStrings = (smt2: string): string => {
  const len = smt2.length
  let out = ""
  let i = 0
  while (i < len) {
    const ch = smt2[i] ?? ""
    if (ch === "|") {
      const end = smt2.indexOf("|", i + 1)
      const next = end < 0 ? len : end + 1
      out += smt2.slice(i, next)
      i = next
      continue
    }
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

const isFalseAssertionForm = (formText: string): boolean => {
  const compact = formText.replaceAll(/\s+/g, " ").trim()
  return /^\(assert\s+false\s*\)$/.test(compact) || /^\(assert\s+\(\s*not\s+true\s*\)\s*\)$/.test(compact)
}

/**
 * Return true if the SMT-LIB2 script declares at least one symbolic constant or function
 * (`declare-const` / `declare-fun`) referenced directly or via `define-const` / `define-fun`
 * inside at least one `(assert ...)` form.
 */
export const hasFreeSymbolicTerms = (smt2: string): boolean => hasSymbols(parseSmtScript(smt2).forms)

const hasSymbols = (forms: readonly SmtForm[]): boolean => {
  const symbolic = new Set<string>()
  const defs: { readonly name: string; readonly tokens: readonly string[] }[] = []
  const assertTokens: string[][] = []

  for (const form of forms) {
    const tokens = form.tokens.map((token) => (token.startsWith("|") ? token.slice(1, -1) : token))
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
export const checkSmtVacuity = (smt2: string, script: SmtScript = parseSmtScript(smt2)): VacuityReport => {
  const asserts = script.forms.filter((f) => f.head === "assert")
  const reasons: string[] = script.error ? [script.error] : []
  if (asserts.length === 0) {
    reasons.push("SMT query contains zero assertions")
  }
  for (const a of asserts) {
    if (isFalseAssertionForm(stripSmtCommentsAndStrings(a.text).replace(/^\(\s+/, "("))) {
      reasons.push(`SMT query contains vacuous contradiction: ${a.text.replaceAll(/\s+/g, " ").trim()}`)
      break
    }
  }
  if (asserts.length > 0 && !hasSymbols(script.forms)) {
    reasons.push("SMT query contains no free symbolic terms referenced in assertions")
  }
  return { vacuous: reasons.length > 0, assertionCount: asserts.length, reasons }
}

const GOAL_COMMENT_RE = /;\s*(?:@goal|negated\s+goal|goal)\b/i
const NAMED_GOAL_RE = /:named\s+(?:\|[^|]*goal[^|]*\||[^\s()]*goal[^\s()]*)/i
const selectGoalAssert = (smt2: string, forms: readonly SmtForm[]): { readonly start: number; readonly end: number; readonly text: string } | undefined => {
  const assertEntries: { readonly form: (typeof forms)[number]; readonly leading: string }[] = []
  let prevEnd = 0
  for (const f of forms) {
    const leading = smt2.slice(prevEnd, f.start)
    prevEnd = f.end
    if (f.head === "assert") assertEntries.push({ form: f, leading })
  }
  if (assertEntries.length < 2) return undefined
  const byComment = [...assertEntries].reverse().find((e) => GOAL_COMMENT_RE.test(e.leading))
  if (byComment !== undefined) return byComment.form
  const byName = [...assertEntries].reverse().find((e) => NAMED_GOAL_RE.test(stripSmtCommentsAndStrings(e.form.text)))
  if (byName !== undefined) return byName.form
  return assertEntries[assertEntries.length - 1]?.form
}

/**
 * Build a precondition-satisfiability probe by dropping one goal `(assert ...)` form
 * and stripping solver control directives, preserving original string literals verbatim.
 *
 * Goal selection priority (requires at least 2 assertions):
 * 1. An `(assert ...)` immediately preceded by a `; goal`, `; negated goal`, or `; @goal` comment marker.
 * 2. A `:named` assertion whose identifier contains `goal` (case-insensitive).
 * 3. The final assertion. Never infer the goal from the presence of a negation.
 * Emitters placing the goal before further assumptions must mark it explicitly.
 */
export const buildSmtPreconditionProbe = (smt2: string): string | undefined => {
  const { forms } = parseSmtScript(smt2)
  const targetAssert = selectGoalAssert(smt2, forms)
  if (targetAssert === undefined) return undefined
  const kept: string[] = []
  for (const f of forms) {
    if (f.start === targetAssert.start) continue
    if (f.head === "check-sat" || f.head === "exit" || f.head.startsWith("get-")) continue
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
  if (res !== "sat") {
    return { ...staticCheck, inconclusive: res, reasons: ["precondition satisfiability was not established (" + res + ")"] }
  }
  return staticCheck
}
