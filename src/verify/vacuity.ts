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
  let i = 0
  while (i < smt2.length) {
    const ch = smt2[i]!
    if (/\s/.test(ch)) {
      i += 1
      continue
    }
    if (ch === ";") {
      while (i < smt2.length && smt2[i] !== "\n") i += 1
      continue
    }
    if (ch === "(") {
      const start = i
      let depth = 0
      while (i < smt2.length) {
        const c = smt2[i]!
        if (c === ";") {
          while (i < smt2.length && smt2[i] !== "\n") i += 1
          continue
        }
        if (c === '"') {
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
        if (c === "(") depth += 1
        else if (c === ")") {
          depth -= 1
          if (depth === 0) {
            i += 1
            break
          }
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

/**
 * Build a precondition-satisfiability probe by dropping the final `(assert ...)` (assumed to be the negated goal)
 * and stripping `(get-model)` / `(get-unsat-core)` directives, preserving original string literals verbatim.
 */
export const buildSmtPreconditionProbe = (smt2: string): string | undefined => {
  const forms = scanSmtOriginalForms(smt2)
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

/** Strip Dafny line/block comments, regular strings, verbatim @"..." strings, and '...' char literals while keeping newlines. */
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
    if (dfy[i] === "@" && dfy[i + 1] === '"') {
      out += '""'
      i += 2
      while (i < dfy.length) {
        if (dfy[i] === '"' && dfy[i + 1] === '"') {
          i += 2
          continue
        }
        if (dfy[i] === '"') {
          i += 1
          break
        }
        if (dfy[i] === "\n") out += "\n"
        i += 1
      }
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
        if (dfy[i] === "\n") out += "\n"
        i += 1
      }
      continue
    }
    if (dfy[i] === "'" && (i === 0 || !/[A-Za-z0-9_?']/.test(dfy[i - 1]!))) {
      out += "''"
      i += 1
      while (i < dfy.length) {
        if (dfy[i] === "\\") {
          i += 2
          continue
        }
        if (dfy[i] === "'") {
          i += 1
          break
        }
        if (dfy[i] === "\n") {
          out += "\n"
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

const findBodylessLemmaOrMethod = (cleaned: string): string | undefined => {
  const declRe = /\b(?:lemma|method)\s+([A-Za-z_][A-Za-z0-9_']*)/g
  const boundaryRe = /^(?:lemma|method|function|predicate|datatype|codatatype|class|trait|module|const|type|newtype|import|export)\b/
  for (const m of cleaned.matchAll(declRe)) {
    const name = m[1]!
    let i = (m.index ?? 0) + m[0].length
    while (i < cleaned.length && /\s/.test(cleaned[i]!)) i += 1
    if (cleaned[i] === "<") {
      let angleDepth = 0
      while (i < cleaned.length) {
        const gch = cleaned[i]!
        if (gch === "<") angleDepth += 1
        else if (gch === ">") {
          angleDepth -= 1
          if (angleDepth === 0) {
            i += 1
            break
          }
        }
        i += 1
      }
    }
    let parenDepth = 0
    let bracketDepth = 0
    let letDepth = 0
    let hasBody = false
    while (i < cleaned.length) {
      const ch = cleaned[i]!
      if (ch === "(") parenDepth += 1
      else if (ch === ")") parenDepth = Math.max(0, parenDepth - 1)
      else if (ch === "[") bracketDepth += 1
      else if (ch === "]") bracketDepth = Math.max(0, bracketDepth - 1)
      else if (parenDepth === 0 && bracketDepth === 0) {
        if (ch === "{") {
          if (cleaned[i + 1] === ":") {
            // Skip attribute block {:...}
            let attrDepth = 1
            i += 1
            while (i < cleaned.length && attrDepth > 0) {
              if (cleaned[i] === "{") attrDepth += 1
              else if (cleaned[i] === "}") attrDepth -= 1
              i += 1
            }
            continue
          }
          hasBody = true
          break
        }
        if (ch === ";") {
          if (letDepth > 0) {
            letDepth -= 1
            i += 1
            continue
          }
          break
        }
        if (/[A-Za-z_]/.test(ch) && (i === 0 || !/[A-Za-z0-9_']/.test(cleaned[i - 1]!))) {
          if (/^var\b/.test(cleaned.slice(i))) {
            letDepth += 1
            i += 3
            continue
          }
          if (boundaryRe.test(cleaned.slice(i))) break
        }
      }
      i += 1
    }
    if (!hasBody) return name
  }
  return undefined
}

/** Statically detect vacuous Dafny files: zero obligations, `requires false`, `assert false`, `assume`, `{:axiom}`, bodyless lemma/method, or `ensures true`-only. */
export const checkDafnyVacuity = (dfy: string): VacuityReport => {
  const cleaned = stripDafnyComments(dfy)
  const ensuresMatches = [...cleaned.matchAll(/\bensures\s+([^;\n{]+)/g)]
  const assertMatches = [...cleaned.matchAll(/\bassert\s+([^;\n{]+)/g)]
  const requiresMatches = [...cleaned.matchAll(/\brequires\s+([^;\n{]+)/g)]
  const totalObligations = ensuresMatches.length + assertMatches.length
  const reasons: string[] = []

  if (/\bassume\b/.test(cleaned)) {
    reasons.push("Dafny program contains assume statement")
  }
  if (/\{\s*:axiom\b/.test(cleaned)) {
    reasons.push("Dafny program contains {:axiom} attribute")
  }
  const bodyless = findBodylessLemmaOrMethod(cleaned)
  if (bodyless !== undefined) {
    reasons.push(`Dafny declaration '${bodyless}' has no body`)
  }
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
