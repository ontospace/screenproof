// Dafny-specific static vacuity checker (comments, obligations, axioms, contradictions, tautologies).
import type { VacuityReport } from "./vacuity"

import { stripDafnyComments } from "./dafny-strip-comments"
export { stripDafnyComments } from "./dafny-strip-comments"

const NON_BODY_BRACE_KEYWORDS = new Set(["in", "set", "iset", "map", "imap", "multiset", "then", "else", "requires", "ensures", "decreases", "reads", "modifies", "invariant"])

const isClosingGenericAngle = (cleaned: string, gtIdx: number): boolean => {
  let depth = 1
  for (let i = gtIdx - 1; i >= 0; i -= 1) {
    const c = cleaned[i] ?? ""
    if (c === "\n" || c === ";") return false
    if (c === ">") depth += 1
    else if (c === "<") {
      depth -= 1
      if (depth === 0) return i > 0 && /[A-Za-z0-9_']/.test(cleaned[i - 1] ?? "")
    }
  }
  return false
}

const isCharAt = (s: string, idx: number, expected: string): boolean => {
  //@ requires idx >= 0 && idx < s.length
  //@ ensures \result == (s[idx] == expected)
  return s[idx] === expected
}

const isNonBodyOpenBrace = (cleaned: string, braceIdx: number): boolean => {
  if (braceIdx + 1 < cleaned.length && isCharAt(cleaned, braceIdx + 1, ":")) return true
  let j = braceIdx - 1
  while (j >= 0 && /\s/.test(cleaned[j] ?? "")) j -= 1
  if (j < 0) return false
  const ch = cleaned[j] ?? ""
  if (ch === ">" && isClosingGenericAngle(cleaned, j)) return false
  if (ch === "|" && cleaned[j - 1] !== "|") return false
  if ("=<>+-*([,:|&".includes(ch)) return true
  let k = j
  while (k >= 0 && /[A-Za-z0-9_']/.test(cleaned[k] ?? "")) k -= 1
  const word = cleaned.slice(k + 1, j + 1)
  return NON_BODY_BRACE_KEYWORDS.has(word)
}

const skipBalancedBraces = (cleaned: string, startIdx: number): number => {
  let depth = 1
  let i = startIdx + 1
  while (i < cleaned.length && depth > 0) {
    if (cleaned[i] === "{") depth += 1
    else if (cleaned[i] === "}") depth -= 1
    i += 1
  }
  return i
}

const extractDeclHeader = (cleaned: string, start: number, end: number): string => {
  let parenDepth = 0
  let bracketDepth = 0
  let i = start
  while (i < end) {
    const ch = cleaned[i] ?? ""
    if (ch === "(") parenDepth += 1
    else if (ch === ")") parenDepth = Math.max(0, parenDepth - 1)
    else if (ch === "[") bracketDepth += 1
    else if (ch === "]") bracketDepth = Math.max(0, bracketDepth - 1)
    else if (ch === "{" && parenDepth === 0 && bracketDepth === 0) {
      if (isNonBodyOpenBrace(cleaned, i)) {
        i = skipBalancedBraces(cleaned, i)
        continue
      }
      break
    }
    i += 1
  }
  return cleaned.slice(start, i)
}

const findBodylessLemmaOrMethod = (cleaned: string): string | undefined => {
  const len = cleaned.length
  const declRe = /\b(lemma|method|function|predicate)\s+(?:\{:isolate_assertions\}\s+)?([A-Za-z_][A-Za-z0-9_']*)/g
  const boundaryRe = /^(?:lemma|method|function|predicate|datatype|codatatype|class|trait|module|const|type|newtype|import|export)\b/
  for (const m of cleaned.matchAll(declRe)) {
    const kind = m[1] ?? ""
    const name = m[2] ?? ""
    const declStart = m.index ?? 0
    let i = declStart + m[0].length
    while (i < len && /\s/.test(cleaned[i] ?? "")) i += 1
    if (i < len && cleaned[i] === "<") {
      let angleDepth = 0
      while (i < len) {
        const gch = cleaned[i] ?? ""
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
    while (i < len) {
      const ch = cleaned[i] ?? ""
      if (ch === "(") parenDepth += 1
      else if (ch === ")") parenDepth = Math.max(0, parenDepth - 1)
      else if (ch === "[") bracketDepth += 1
      else if (ch === "]") bracketDepth = Math.max(0, bracketDepth - 1)
      else if (parenDepth === 0 && bracketDepth === 0) {
        if (ch === "{") {
          if (isNonBodyOpenBrace(cleaned, i)) {
            i = skipBalancedBraces(cleaned, i)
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
        if (/[A-Za-z_]/.test(ch) && (i === 0 || !/[A-Za-z0-9_']/.test(cleaned[i - 1] ?? ""))) {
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
    if (!hasBody) {
      if (kind === "lemma" || kind === "method") return name
      if (/\bensures\b/.test(cleaned.slice(declStart, i))) return name
    }
  }
  return undefined
}

const unwrapParens = (s: string): string => {
  let t = s.trim()
  while (t.startsWith("(") && t.endsWith(")")) {
    let depth = 0
    let ok = true
    for (let i = 0; i < t.length; i += 1) {
      if (t[i] === "(") depth += 1
      else if (t[i] === ")") depth -= 1
      if (depth === 0 && i < t.length - 1) {
        ok = false
        break
      }
    }
    if (!ok) break
    t = t.slice(1, -1).trim()
  }
  return t
}

const splitTopOp = (s: string, op: string): readonly string[] => {
  const parts: string[] = []
  let depth = 0
  let start = 0
  for (let i = 0; i < s.length; i += 1) {
    const ch = s[i] ?? ""
    if (ch === "(" || ch === "[" || ch === "{") depth += 1
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1)
    else if (depth === 0 && s.startsWith(op, i)) {
      parts.push(s.slice(start, i).trim())
      i += op.length - 1
      start = i + 1
    }
  }
  parts.push(s.slice(start).trim())
  return parts
}

const invertComparisonOp = (op: string): string => {
  //@ ensures op == ">=" ==> \result == "<"
  //@ ensures op == "<" ==> \result == ">="
  //@ ensures op == ">" ==> \result == "<="
  //@ ensures (op != ">=" && op != "<" && op != ">") ==> \result == ">"
  return op === ">=" ? "<" : op === "<" ? ">=" : op === ">" ? "<=" : ">"
}

const isBoundsContradictory = (lo: number, loInc: boolean, hi: number, hiInc: boolean): boolean => {
  //@ ensures lo > hi ==> \result
  //@ ensures (lo == hi && (!loInc || !hiInc)) ==> \result
  //@ ensures (lo < hi || (lo == hi && loInc && hiInc)) ==> !\result
  return lo > hi || (lo === hi && (!loInc || !hiInc))
}

const isEqOutsideLowerBound = (eq: number, lo: number, loInc: boolean): boolean => {
  //@ ensures eq < lo ==> \result
  //@ ensures (eq == lo && !loInc) ==> \result
  //@ ensures (eq > lo || (eq == lo && loInc)) ==> !\result
  return eq < lo || (eq === lo && !loInc)
}

const isEqOutsideUpperBound = (eq: number, hi: number, hiInc: boolean): boolean => {
  //@ ensures eq > hi ==> \result
  //@ ensures (eq == hi && !hiInc) ==> \result
  //@ ensures (eq < hi || (eq == hi && hiInc)) ==> !\result
  return eq > hi || (eq === hi && !hiInc)
}

const isLiteralFalseAssert = (expr: string): boolean => {
  //@ ensures \result == (expr == "false" || expr == "!true" || expr == "(false)")
  return expr === "false" || expr === "!true" || expr === "(false)"
}

const evalConstArith = (raw: string): number | undefined => {
  const tokens = raw.match(/\d+(?:\.\d+)?|[()+\-*/%]/g)
  if (tokens === null || tokens.join("") !== raw.replaceAll(/\s+/g, "")) return undefined
  let i = 0
  const parseBin = (ops: readonly string[], next: () => number | undefined): number | undefined => {
    let l = next()
    while (l !== undefined && ops.includes(tokens[i] ?? "")) {
      const op = tokens[i++] ?? ""
      const r = next()
      if (r === undefined || ((op === "/" || op === "%") && (r === 0 || (op === "/" && l % r !== 0)))) return undefined
      l = op === "+" ? l + r : op === "-" ? l - r : op === "*" ? l * r : op === "/" ? l / r : l % r
    }
    return l
  }
  const parseUnary = (): number | undefined => {
    const t = tokens[i++]
    if (t === "+") return parseUnary()
    if (t === "-") {
      const v = parseUnary()
      return v === undefined ? undefined : -v
    }
    if (t === "(") {
      const v = parseBin(["+", "-"], () => parseBin(["*", "/", "%"], parseUnary))
      return tokens[i++] === ")" ? v : undefined
    }
    return t !== undefined && /^\d/.test(t) ? Number(t) : undefined
  }
  const res = parseBin(["+", "-"], () => parseBin(["*", "/", "%"], parseUnary))
  return i === tokens.length && res !== undefined && Number.isFinite(res) ? res : undefined
}

const evalConstCmp = (e: string): boolean | undefined => {
  for (const op of ["==", "!=", "<=", ">=", "<", ">"] as const) {
    const pair = splitTopOp(e, op)
    if (pair.length !== 2) continue
    const l = evalConstArith(pair[0] ?? ""),
      r = evalConstArith(pair[1] ?? "")
    if (l === undefined || r === undefined) return undefined
    return op === "==" ? l === r : op === "!=" ? l !== r : op === "<" ? l < r : op === "<=" ? l <= r : op === ">" ? l > r : l >= r
  }
  return undefined
}

const evalConstBool = (raw: string): boolean | undefined => {
  const e = unwrapParens(raw.replaceAll(/\s+/g, " "))
  if (e === "true" || e === "false") return e === "true"
  if (e.startsWith("!") && !e.startsWith("!=")) {
    const v = evalConstBool(e.slice(1))
    return v === undefined ? undefined : !v
  }
  for (const [op, shortVal] of [
    ["||", true],
    ["&&", false],
  ] as const) {
    const parts = splitTopOp(e, op)
    if (parts.length < 2) continue
    const vals = parts.map(evalConstBool)
    return vals.includes(shortVal) ? shortVal : vals.every((v) => v === !shortVal) ? !shortVal : undefined
  }
  return evalConstCmp(e)
}

const stripZeroIdentity = (raw: string): string => {
  let s = unwrapParens(raw)
  s = s.replace(/\s*[+-]\s*0(?:\.0+)?$/, "")
  s = s.replace(/^0(?:\.0+)?\s*\+\s*/, "")
  s = s.replace(/\s*\*\s*1(?:\.0+)?$/, "")
  s = s.replace(/^1(?:\.0+)?\s*\*\s*/, "")
  return unwrapParens(s)
}

const isTautologyExpr = (raw: string): boolean => {
  const e = unwrapParens(raw.replaceAll(/\s+/g, " "))
  if (evalConstBool(e) === true) return true
  const ors = splitTopOp(e, "||").map(unwrapParens)
  if (ors.length >= 2) {
    const set = new Set(ors)
    for (const part of ors) {
      if (isTautologyExpr(part)) return true
      if (part.startsWith("!") && set.has(unwrapParens(part.slice(1)))) return true
      const mBool = /^([A-Za-z_][A-Za-z0-9_.]*)\s*==\s*(true|false)$/.exec(part)
      if (mBool !== null && set.has(`${mBool[1] ?? ""} == ${mBool[2] === "true" ? "false" : "true"}`)) return true
      const mCmp = /^([A-Za-z_][A-Za-z0-9_.]*)\s*(>=|<|>|<=)\s*(-?\d+(?:\.\d+)?)$/.exec(part)
      if (mCmp !== null) {
        const inv = invertComparisonOp(mCmp[2] ?? "")
        if (ors.some((o) => o.replaceAll(/\s+/g, " ") === `${mCmp[1] ?? ""} ${inv} ${mCmp[3] ?? ""}`)) return true
      }
    }
    return false
  }
  const ands = splitTopOp(e, "&&")
  if (ands.length >= 2) return ands.every(isTautologyExpr)
  for (const op of ["==", ">=", "<="] as const) {
    const pair = splitTopOp(e, op)
    if (pair.length !== 2) continue
    const norm = (x: string): string => stripZeroIdentity(x).replace(/^([A-Za-z_][A-Za-z0-9_.'[\]]*)\s*-\s*\1$/, "0")
    if (norm(pair[0] ?? "") === norm(pair[1] ?? "")) return true
  }
  return false
}

const hasContradictoryConjuncts = (requiresExprs: readonly string[]): string | undefined => {
  const atoms: string[] = []
  for (const r of requiresExprs) for (const part of splitTopOp(unwrapParens(r.replaceAll(/\s+/g, " ")), "&&")) atoms.push(unwrapParens(part))
  const seen = new Set(atoms)
  const bounds = new Map<string, { lo?: number; loInc?: boolean; hi?: number; hiInc?: boolean; eq?: number }>()
  for (const a of atoms) {
    if (a === "false" || a === "!true") return `requires ${a}`
    if (a.startsWith("!") && seen.has(unwrapParens(a.slice(1)))) return `${a} && ${unwrapParens(a.slice(1))}`
    if (evalConstBool(a) === false) return a
    const eqPair = /^([A-Za-z_][A-Za-z0-9_.]*)\s*==\s*([A-Za-z_][A-Za-z0-9_.]*)$/.exec(a)
    if (eqPair !== null) {
      const lhs = eqPair[1] ?? ""
      const rhs = eqPair[2] ?? ""
      if (seen.has(`${lhs} != ${rhs}`) || seen.has(`${rhs} != ${lhs}`)) return `${a} contradicts !=`
    }
    const numCmp = /^([A-Za-z_][A-Za-z0-9_.]*)\s*(==|<|<=|>|>=)\s*(-?\d+(?:\.\d+)?)$/.exec(a)
    if (numCmp !== null) {
      const key = numCmp[1] ?? ""
      const op = numCmp[2] ?? ""
      const val = Number(numCmp[3] ?? "")
      const b = bounds.get(key) ?? {}
      if (op === "==") {
        if (b.eq !== undefined && b.eq !== val) return `${key} == ${b.eq} && ${a}`
        b.eq = val
      } else if (op === ">" || op === ">=") {
        if (b.lo === undefined || val > b.lo || (val === b.lo && op === ">")) {
          b.lo = val
          b.loInc = op === ">="
        }
      } else if (b.hi === undefined || val < b.hi || (val === b.hi && op === "<")) {
        b.hi = val
        b.hiInc = op === "<="
      }
      if (b.lo !== undefined && b.hi !== undefined && isBoundsContradictory(b.lo, b.loInc === true, b.hi, b.hiInc === true)) return `contradictory bounds on ${key}`
      if (
        b.eq !== undefined &&
        ((b.lo !== undefined && isEqOutsideLowerBound(b.eq, b.lo, b.loInc === true)) || (b.hi !== undefined && isEqOutsideUpperBound(b.eq, b.hi, b.hiInc === true)))
      ) {
        return `contradictory equality/bound on ${key}`
      }
      bounds.set(key, b)
    }
  }
  return undefined
}

const checkMemberVacuity = (cleaned: string, reasons: string[]): void => {
  const declRe = /\b(?:method|function|predicate|lemma)\s+(?:\{:isolate_assertions\}\s+)?([A-Za-z_][A-Za-z0-9_']*)/g
  const matches = [...cleaned.matchAll(declRe)]
  for (let i = 0; i < matches.length; i += 1) {
    const cur = matches[i]
    if (cur === undefined) continue
    const start = cur.index ?? 0
    const nextMatch = i + 1 < matches.length ? matches[i + 1] : undefined
    const end = nextMatch !== undefined ? (nextMatch.index ?? cleaned.length) : cleaned.length
    const header = extractDeclHeader(cleaned, start, end)
    const name = cur[1] ?? ""
    const reqs = [...header.matchAll(/\brequires\s+([^;]+?)(?=\s+(?:requires|ensures|decreases|modifies|reads)\b|\s*$)/g)].map((m) => (m[1] ?? "").trim())
    const enss = [...header.matchAll(/\bensures\s+([^;]+?)(?=\s+(?:requires|ensures|decreases|modifies|reads)\b|\s*$)/g)].map((m) => (m[1] ?? "").trim())
    const contra = reqs.length > 0 ? hasContradictoryConjuncts(reqs) : undefined
    if (contra !== undefined) {
      reasons.push(`Member '${name}' has contradictory precondition: ${contra}`)
      break
    }
    if (enss.length > 0 && enss.every(isTautologyExpr)) {
      reasons.push(`Member '${name}' postconditions are trivially tautological`)
      break
    }
  }
}

/** Loop initiation and preservation are checked even in a method without
 * postconditions. Only count a real loop header with a body. Comments,
 * strings, unproved (free) clauses and invariant true provide no evidence.
 * Bayleaf must still discharge the VCs and return the checked member. */
const loopObligations = (source: string): number => {
  let count = 0
  for (const match of source.matchAll(/\b(?:while|for)\b/g)) {
    const start = match.index
    const header = extractDeclHeader(source, start, source.length)
    if (source[start + header.length] !== "{" || /[;}](?!\s*(?:invariant|decreases|modifies)\b)/.test(header)) continue
    for (const clause of header.matchAll(/\b(free\s+)?invariant\s+(.+?)(?=\s+(?:invariant|decreases|modifies)\b|\s*$)/gs)) {
      const expr = (clause[2] ?? "").trim()
      if (!clause[1] && expr && !isTautologyExpr(expr)) count++
    }
  }
  return count
}

/** Statically detect vacuous Dafny files: zero obligations, contradictory preconditions, `assert false`, `assume`, `expect`, `{:axiom}`, `{:verify false}`, bodyless lemma/method, or tautological `ensures`. */
export const checkDafnyVacuity = (dfy: string): VacuityReport => {
  const cleaned = stripDafnyComments(dfy)
  const ensuresMatches = [...cleaned.matchAll(/\bensures\s+([^;\n{]+)/g)]
  const assertMatches = [...cleaned.matchAll(/\bassert\s+([^;\n{]+)/g)]
  const invariants = loopObligations(cleaned)
  const totalObligations = ensuresMatches.length + assertMatches.length + invariants
  const reasons: string[] = []

  if (/\bassume\b/.test(cleaned)) reasons.push("Dafny program contains assume statement")
  if (/\bexpect\b/.test(cleaned)) reasons.push("Dafny program contains expect statement")
  if (/\{\s*:axiom\b/.test(cleaned)) reasons.push("Dafny program contains {:axiom} attribute")
  if (/\{\s*:verify\s+false\s*\}/.test(cleaned)) reasons.push("Dafny program contains {:verify false} attribute")
  const bodyless = findBodylessLemmaOrMethod(cleaned)
  if (bodyless !== undefined) reasons.push(`Dafny declaration '${bodyless}' has no body`)
  if (totalObligations === 0) reasons.push("Dafny program contains zero ensures/assert obligations or substantive loop invariants")
  for (const m of assertMatches) {
    const expr = (m[1] ?? "").replaceAll(/\s+/g, " ").trim()
    if (isLiteralFalseAssert(expr)) {
      reasons.push(`Dafny assertion is literal false: assert ${expr}`)
      break
    }
  }
  if (invariants === 0 && assertMatches.length > 0 && ensuresMatches.length === 0 && assertMatches.every((m) => isTautologyExpr((m[1] ?? "").replaceAll(/\s+/g, " ").trim()))) {
    reasons.push("Dafny assertions are all trivially tautological")
  }
  checkMemberVacuity(cleaned, reasons)
  return { vacuous: reasons.length > 0, assertionCount: totalObligations, reasons }
}
