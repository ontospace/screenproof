// P23 prototype pollution guard extraction, hasOwn helpers, numeric/container checks, and SMT-LIB2 QF_S guard solver.

import { unwrapExpr } from "../ast-utils"
import type { VcCache } from "../cache"
import type { SmtRunResult } from "../smt"

export { lineOf } from "../ast-utils"
export { isNumericExpr, isNumericTypeNode, isSafeArrayOrMapType, isSafeContainerInit, isSafeIndexExpr } from "./safe-types"
export type TsModule = typeof import("typescript")

export const DANGEROUS_KEYS = ["__proto__", "constructor", "prototype"] as const

export const DANGEROUS_KEY_SET: ReadonlySet<string> = new Set(DANGEROUS_KEYS)

export const EMPTY_STRING_SET: ReadonlySet<string> = new Set()

export const SENSITIVE_SINKS = new Set(["innerHTML", "outerHTML", "insertAdjacentHTML", "eval", "Function", "src", "href", "fetch"])

export const SAFE_GLOBALS = new Set(
  "console Math JSON Object Array Map Set WeakMap WeakSet Date Number String Boolean Symbol BigInt Error Promise RegExp Reflect Proxy URL URLSearchParams Uint8Array encodeURIComponent decodeURIComponent parseInt parseFloat isNaN isFinite setTimeout clearTimeout setInterval clearInterval requestAnimationFrame addEventListener removeEventListener location history navigator document window globalThis fetch localStorage sessionStorage crypto trustedTypes performance".split(
    " "
  )
)

const getExprKeyText = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").Expression): string => (ts.isIdentifier(expr) ? expr.text : expr.getText(sf))

const addToMapSet = (map: Map<string, Set<string>>, key: string, val: string): void => {
  let set = map.get(key)
  if (set === undefined) {
    set = new Set<string>()
    map.set(key, set)
  }
  set.add(val)
}

const isObjProto = (ts: TsModule, e: import("typescript").Expression): boolean =>
  ts.isPropertyAccessExpression(e) && e.name.text === "prototype" && ts.isIdentifier(e.expression) && e.expression.text === "Object"
const isHasOwnProp = (ts: TsModule, e: import("typescript").Expression): boolean =>
  ts.isPropertyAccessExpression(e) && e.name.text === "hasOwnProperty" && isObjProto(ts, e.expression)
const isObjectIdent = (ts: TsModule, e: import("typescript").Expression): boolean => ts.isIdentifier(e) && e.text === "Object"
const isHasOwnCall = (ts: TsModule, expr: import("typescript").Expression): boolean => {
  if (!ts.isPropertyAccessExpression(expr)) return false
  return expr.name.text === "hasOwn" ? isObjectIdent(ts, expr.expression) : expr.name.text === "call" && isHasOwnProp(ts, expr.expression)
}

/** Return true when `excluded` deterministically blocks all three dangerous prototype keys. */
export const blocksAllDangerousKeys = (excluded: ReadonlySet<string>): boolean => DANGEROUS_KEYS.every((k) => excluded.has(k))

/** Extract literal string members from an array literal, `new Set([...])`, or `z.enum([...])` expression. */
export const extractStringSetValues = (ts: TsModule, rawExpr: import("typescript").Expression): Set<string> => {
  const expr = unwrapExpr(ts, rawExpr)
  const out = new Set<string>()
  if (ts.isArrayLiteralExpression(expr)) {
    for (const el of expr.elements) if (ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el)) out.add(el.text)
  } else if (
    ts.isNewExpression(expr) &&
    ts.isIdentifier(expr.expression) &&
    expr.expression.text === "Set" &&
    expr.arguments?.[0] !== undefined &&
    ts.isArrayLiteralExpression(expr.arguments[0])
  ) {
    for (const el of expr.arguments[0].elements) if (ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el)) out.add(el.text)
  } else if (
    ts.isCallExpression(expr) &&
    ts.isPropertyAccessExpression(expr.expression) &&
    expr.expression.name.text === "enum" &&
    expr.arguments[0] !== undefined &&
    ts.isArrayLiteralExpression(expr.arguments[0])
  ) {
    for (const el of expr.arguments[0].elements) if (ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el)) out.add(el.text)
  }
  return out
}

/** Collect all `keyExpr -> excluded key literals` guaranteed when `cond` holds in a single pass. */
export const collectAllExcludedKeysFromCond = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  cond: import("typescript").Expression,
  negated: boolean,
  constSets: ReadonlyMap<string, ReadonlySet<string>>,
  out?: Map<string, Set<string>>
): Map<string, Set<string>> | undefined => {
  let acc = out
  const visit = (expr: import("typescript").Expression, neg: boolean): void => {
    if (ts.isParenthesizedExpression(expr)) {
      visit(expr.expression, neg)
      return
    }
    if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
      visit(expr.operand, !neg)
      return
    }
    if (ts.isBinaryExpression(expr)) {
      const op = expr.operatorToken.kind
      if (!neg && op === ts.SyntaxKind.AmpersandAmpersandToken) {
        visit(expr.left, false)
        visit(expr.right, false)
        return
      }
      if (neg && op === ts.SyntaxKind.BarBarToken) {
        visit(expr.left, true)
        visit(expr.right, true)
        return
      }
      const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
      const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
      const isSafeEq = (!neg && isEq) || (neg && isNeq)
      if ((!neg && isNeq) || (neg && isEq)) {
        if (ts.isStringLiteral(expr.right)) {
          acc ??= new Map()
          addToMapSet(acc, getExprKeyText(ts, sf, expr.left), expr.right.text)
        }
        if (ts.isStringLiteral(expr.left)) {
          acc ??= new Map()
          addToMapSet(acc, getExprKeyText(ts, sf, expr.right), expr.left.text)
        }
      } else if (isSafeEq) {
        const rhsLit = ts.isStringLiteral(expr.right) ? expr.right.text : undefined
        const lhsLit = ts.isStringLiteral(expr.left) ? expr.left.text : undefined
        if (rhsLit !== undefined && !DANGEROUS_KEY_SET.has(rhsLit)) {
          acc ??= new Map()
          for (const k of DANGEROUS_KEYS) addToMapSet(acc, getExprKeyText(ts, sf, expr.left), k)
        } else if (lhsLit !== undefined && !DANGEROUS_KEY_SET.has(lhsLit)) {
          acc ??= new Map()
          for (const k of DANGEROUS_KEYS) addToMapSet(acc, getExprKeyText(ts, sf, expr.right), k)
        }
      } else if (!neg && (op === ts.SyntaxKind.GreaterThanEqualsToken || op === ts.SyntaxKind.GreaterThanToken) && ts.isNumericLiteral(expr.right)) {
        acc ??= new Map()
        for (const k of DANGEROUS_KEYS) addToMapSet(acc, getExprKeyText(ts, sf, expr.left), k)
      }
      return
    }
    if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
      const method = expr.expression.name.text
      const arg0 = expr.arguments[0]
      if ((method === "includes" || method === "has") && arg0 !== undefined) {
        const recv = expr.expression.expression
        const vals = ts.isIdentifier(recv) ? constSets.get(recv.text) : extractStringSetValues(ts, recv)
        if (vals !== undefined && vals.size > 0) {
          const key = getExprKeyText(ts, sf, arg0),
            bareKey = key.replace(/!$/, "")
          const addKeys = neg ? vals : !vals.has("__proto__") && !vals.has("constructor") && !vals.has("prototype") ? DANGEROUS_KEYS : undefined
          if (addKeys !== undefined) {
            acc ??= new Map()
            for (const k of addKeys) {
              addToMapSet(acc, key, k)
              if (bareKey !== key) addToMapSet(acc, bareKey, k)
            }
          }
        }
      }
    }
  }
  visit(cond, negated)
  return acc
}

/** Extract `obj::key` pairs guarded by `Object.hasOwn` or `hasOwnProperty.call` inside a condition. */
export const collectHasOwnPairs = (ts: TsModule, sf: import("typescript").SourceFile, cond: import("typescript").Expression, out: Set<string>, negated = false): void => {
  if (ts.isParenthesizedExpression(cond)) {
    collectHasOwnPairs(ts, sf, cond.expression, out, negated)
    return
  }
  if (ts.isPrefixUnaryExpression(cond) && cond.operator === ts.SyntaxKind.ExclamationToken) {
    collectHasOwnPairs(ts, sf, cond.operand, out, !negated)
    return
  }
  if (ts.isBinaryExpression(cond) && !negated && cond.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    collectHasOwnPairs(ts, sf, cond.left, out, false)
    collectHasOwnPairs(ts, sf, cond.right, out, false)
    return
  }
  if (!negated && ts.isCallExpression(cond) && isHasOwnCall(ts, cond.expression)) {
    const arg0 = cond.arguments[0]
    const arg1 = cond.arguments[1]
    if (arg0 !== undefined && arg1 !== undefined) {
      out.add(`${getExprKeyText(ts, sf, arg0)}::${getExprKeyText(ts, sf, arg1)}`)
    }
  }
}

/** Escape double quotes as `""` for SMT-LIB2 string literals. */
export const escapeSmtString = (s: string): string => s.replace(/"/g, '""')

/** Emit an SMT-LIB2 query checking whether `excluded` and optional string guard clauses block all dangerous prototype keys. */
export const buildGuardSmt2 = (excluded: ReadonlySet<string>, extraClauses: readonly string[] = []): string => {
  const guardClauses = [...[...excluded].map((k) => `(not (= k "${escapeSmtString(k)}"))`), ...extraClauses]
  const guard = guardClauses.length > 0 ? `(and ${guardClauses.join(" ")})` : "true"
  return [
    "; Screenproof P23 prototype pollution guard dominance check",
    "(set-logic ALL)",
    "(declare-const k String)",
    `(assert ${guard})`,
    `(assert (or (= k "__proto__") (= k "constructor") (= k "prototype")))`,
    "(check-sat)",
    "(get-model)",
  ].join("\n")
}

const WORD_RE = `(re.union (re.range "a" "z") (re.range "A" "Z") (re.range "0" "9") (str.to_re "_"))`
const reEscMap: Readonly<Record<string, string>> = { d: `(re.range "0" "9")`, w: WORD_RE, s: `(re.union (str.to_re " ") (str.to_re "\\t"))` }
const reEsc = (esc: string): string => reEscMap[esc] ?? `(str.to_re "${escapeSmtString(esc)}")`
const reEscStep = (pat: string, i: number): readonly [string, number] => [reEsc(pat[i + 1]!), i + 2]
const reRangeStep = (pat: string, i: number): readonly [string, number] => [`(re.range "${escapeSmtString(pat[i]!)}" "${escapeSmtString(pat[i + 2]!)}")`, i + 3]
const reCharStep = (pat: string, i: number, end: number): readonly [string, number] => {
  if (i + 1 < end && pat[i] === "\\") return reEscStep(pat, i)
  return i + 2 < end && pat[i + 1] === "-" ? reRangeStep(pat, i) : [`(str.to_re "${escapeSmtString(pat[i]!)}")`, i + 1]
}
const bracketEndOf = (pat: string, idx: number): number => {
  const end = pat.indexOf("]", idx + 1)
  return pat[idx + 1] === "^" ? -1 : end
}
const reJoinUnion = (items: readonly string[]): string | undefined => (items.length === 0 ? undefined : items.length === 1 ? items[0] : `(re.union ${items.join(" ")})`)
const reBracketAtom = (pat: string, idx: number): { readonly re: string; readonly next: number } | undefined => {
  const end = bracketEndOf(pat, idx)
  if (end < 0) return undefined
  const items: string[] = []
  for (let i = idx + 1; i < end;) {
    const [re, next] = reCharStep(pat, i, end)
    items.push(re)
    i = next
  }
  const re = reJoinUnion(items)
  return re === undefined ? undefined : { re, next: end + 1 }
}
const groupDepthDelta = (ch: string | undefined): number => (ch === "(" ? 1 : ch === ")" ? -1 : 0)
const groupStep = (pat: string, j: number, st: { depth: number }): number => {
  if (pat[j] === "\\") return j + 2
  st.depth += groupDepthDelta(pat[j])
  return j + 1
}
const findGroupEnd = (pat: string, start: number): number => {
  const st = { depth: 1 }
  let j = start
  while (j < pat.length && st.depth > 0) j = groupStep(pat, j, st)
  return st.depth === 0 ? j : -1
}
const groupInnerStart = (pat: string, idx: number): number => (pat.slice(idx, idx + 3) === "(?:" ? idx + 3 : idx + 1)
const reGroupAtom = (pat: string, idx: number): { readonly re: string; readonly next: number } | undefined => {
  const start = groupInnerStart(pat, idx),
    end = findGroupEnd(pat, start)
  const inner = end > start ? compileRegexToSmtRe(pat.slice(start, end - 1)) : undefined
  return inner === undefined ? undefined : { re: inner, next: end }
}
const reEscapeAtom = (pat: string, idx: number): { readonly re: string; readonly next: number } | undefined =>
  pat[idx + 1] === undefined ? undefined : { re: reEsc(pat[idx + 1]!), next: idx + 2 }
const reAtomDispatch: Readonly<Record<string, (pat: string, idx: number) => { readonly re: string; readonly next: number } | undefined>> = {
  "\\": reEscapeAtom,
  "[": reBracketAtom,
  "(": reGroupAtom,
}
const regexAtomToSmtRe = (pat: string, idx: number): { readonly re: string; readonly next: number } | undefined => {
  const ch = pat[idx]
  if (ch === undefined || ".*+?|)".includes(ch)) return undefined
  const fn = reAtomDispatch[ch]
  return fn !== undefined ? fn(pat, idx) : { re: `(str.to_re "${escapeSmtString(ch)}")`, next: idx + 1 }
}
const RE_QUANTS: Readonly<Record<string, string>> = { "+": "re.+", "*": "re.*", "?": "re.opt" }
const wrapReQuant = (re: string, q: string | undefined): readonly [string, number] => {
  const op = q !== undefined ? RE_QUANTS[q] : undefined
  return op !== undefined ? [`(${op} ${re})`, 1] : [re, 0]
}
const joinReSeq = (parts: readonly string[]): string => (parts.length === 0 ? `(str.to_re "")` : parts.length === 1 ? parts[0]! : `(re.++ ${parts.join(" ")})`)
const compileRegexBranchToSmtRe = (branch: string): string | undefined => {
  const parts: string[] = []
  for (let i = 0; i < branch.length;) {
    const atom = regexAtomToSmtRe(branch, i)
    if (atom === undefined) return undefined
    const [re, adv] = wrapReQuant(atom.re, branch[atom.next])
    parts.push(re)
    i = atom.next + adv
  }
  return joinReSeq(parts)
}
const skipBracketEnd = (pat: string, i: number): number => {
  const end = pat.indexOf("]", i + 1)
  return end < 0 ? pat.length : end
}
const scanPipeStep = (pat: string, i: number, st: { depth: number; start: number; out: string[] }): void => {
  if (pat[i] === "|" && st.depth === 0) {
    st.out.push(pat.slice(st.start, i))
    st.start = i + 1
  } else st.depth += groupDepthDelta(pat[i])
}
const scanTopBranchStep = (pat: string, i: number, st: { depth: number; start: number; out: string[] }): number => {
  if (pat[i] === "\\") return i + 1
  if (pat[i] === "[") return skipBracketEnd(pat, i)
  scanPipeStep(pat, i, st)
  return i
}
const splitTopBranches = (pat: string): string[] => {
  const st = { depth: 0, start: 0, out: [] as string[] }
  let i = 0
  while (i < pat.length) i = scanTopBranchStep(pat, i, st) + 1
  return [...st.out, pat.slice(st.start)]
}
const compileRegexToSmtRe = (pattern: string): string | undefined => {
  const compiled = splitTopBranches(pattern).map(compileRegexBranchToSmtRe)
  if (compiled.some((c) => c === undefined)) return undefined
  return compiled.length === 1 ? compiled[0]! : `(re.union ${compiled.join(" ")})`
}
const regexBodyOf = (text: string): string | undefined => {
  const slash = text.lastIndexOf("/")
  return slash > 0 && !text.slice(slash + 1).includes("i") ? text.slice(1, slash) : undefined
}
const anchorWrap = (core: string, sA: boolean, eA: boolean): string => `(re.++ ${sA ? "" : "re.all "}${core}${eA ? "" : " re.all"})`
const anchorRe = (core: string, sA: boolean, eA: boolean): string => (sA && eA ? core : anchorWrap(core, sA, eA))
const isEndAnchored = (raw: string): boolean => raw.endsWith("$") && !raw.endsWith("\\$")
const formatAnchoredRe = (raw: string): string | undefined => {
  const sA = raw.startsWith("^"),
    eA = isEndAnchored(raw)
  const core = compileRegexToSmtRe(raw.slice(sA ? 1 : 0, eA ? -1 : undefined))
  return core === undefined ? undefined : `(str.in_re k ${anchorRe(core, sA, eA)})`
}
const regexLiteralToSmtMatch = (ts: TsModule, expr: import("typescript").Expression): string | undefined => {
  const raw = ts.isRegularExpressionLiteral(expr) ? regexBodyOf(expr.text) : undefined
  return raw === undefined ? undefined : formatAnchoredRe(raw)
}
const lenCmpSmt = (ts: TsModule, op: import("typescript").SyntaxKind, num: number, neg: boolean): string | undefined => {
  const m: Partial<Record<import("typescript").SyntaxKind, readonly [string, string]>> = {
    [ts.SyntaxKind.LessThanToken]: ["<", ">="],
    [ts.SyntaxKind.LessThanEqualsToken]: ["<=", ">"],
    [ts.SyntaxKind.GreaterThanToken]: [">", "<="],
    [ts.SyntaxKind.GreaterThanEqualsToken]: [">=", "<"],
    [ts.SyntaxKind.EqualsEqualsEqualsToken]: ["=", "distinct"],
    [ts.SyntaxKind.EqualsEqualsToken]: ["=", "distinct"],
    [ts.SyntaxKind.ExclamationEqualsEqualsToken]: ["distinct", "="],
    [ts.SyntaxKind.ExclamationEqualsToken]: ["distinct", "="],
  }
  const pair = m[op]
  return pair === undefined ? undefined : `(${pair[neg ? 1 : 0]} (str.len k) ${num})`
}
const addClause = (map: Map<string, string[]>, key: string, clause: string): void => {
  const list = map.get(key)
  if (list === undefined) map.set(key, [clause])
  else if (!list.includes(clause)) list.push(clause)
}
const STR_PRED_FNS: Readonly<Record<string, (lit: string) => string>> = {
  startsWith: (lit) => `(str.prefixof "${lit}" k)`,
  endsWith: (lit) => `(str.suffixof "${lit}" k)`,
  includes: (lit) => `(str.contains k "${lit}")`,
}
const isStrLitNode = (ts: TsModule, e: import("typescript").Expression | undefined): e is import("typescript").StringLiteralLike =>
  e !== undefined && (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e))
const wrapNeg = (pred: string, neg: boolean): string => (neg ? `(not ${pred})` : pred)
const testCallClause = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  recv: import("typescript").Expression,
  arg0: import("typescript").Expression | undefined,
  neg: boolean
): readonly [string, string] | undefined => {
  if (arg0 === undefined) return undefined
  const m = regexLiteralToSmtMatch(ts, recv)
  return m === undefined ? undefined : [getExprKeyText(ts, sf, arg0), wrapNeg(m, neg)]
}
const strPredCallClause = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  method: string,
  recv: import("typescript").Expression,
  arg0: import("typescript").Expression | undefined,
  neg: boolean
): readonly [string, string] | undefined => {
  const mk = Object.hasOwn(STR_PRED_FNS, method) ? STR_PRED_FNS[method] : undefined
  return mk !== undefined && isStrLitNode(ts, arg0) ? [getExprKeyText(ts, sf, recv), wrapNeg(mk(escapeSmtString(arg0.text)), neg)] : undefined
}
const callSmtClause = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").CallExpression, neg: boolean): readonly [string, string] | undefined => {
  if (!ts.isPropertyAccessExpression(expr.expression)) return undefined
  const m = expr.expression.name.text
  return m === "test"
    ? testCallClause(ts, sf, expr.expression.expression, expr.arguments[0], neg)
    : strPredCallClause(ts, sf, m, expr.expression.expression, expr.arguments[0], neg)
}
const isLengthExpr = (ts: TsModule, e: import("typescript").Expression): e is import("typescript").PropertyAccessExpression =>
  ts.isPropertyAccessExpression(e) && e.name.text === "length"
const binLenSmtClause = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").BinaryExpression, neg: boolean): readonly [string, string] | undefined => {
  if (!isLengthExpr(ts, expr.left) || !ts.isNumericLiteral(expr.right)) return undefined
  const cmp = lenCmpSmt(ts, expr.operatorToken.kind, Number(expr.right.text), neg)
  return cmp === undefined ? undefined : [getExprKeyText(ts, sf, expr.left.expression), cmp]
}
const extractSingleSmtClause = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").Expression, neg: boolean): readonly [string, string] | undefined =>
  ts.isCallExpression(expr) ? callSmtClause(ts, sf, expr, neg) : ts.isBinaryExpression(expr) ? binLenSmtClause(ts, sf, expr, neg) : undefined
const isConjOp = (ts: TsModule, op: import("typescript").SyntaxKind, neg: boolean): boolean => op === (neg ? ts.SyntaxKind.BarBarToken : ts.SyntaxKind.AmpersandAmpersandToken)
const isDisjOp = (ts: TsModule, op: import("typescript").SyntaxKind, neg: boolean): boolean => op === (neg ? ts.SyntaxKind.AmpersandAmpersandToken : ts.SyntaxKind.BarBarToken)
const addDisjClause = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").BinaryExpression, neg: boolean, map: Map<string, string[]>): void => {
  const l = extractSingleSmtClause(ts, sf, expr.left, neg),
    r = extractSingleSmtClause(ts, sf, expr.right, neg)
  if (l !== undefined && r !== undefined && l[0] === r[0]) addClause(map, l[0], `(or ${l[1]} ${r[1]})`)
}
const isNotExpr = (ts: TsModule, e: import("typescript").Expression): e is import("typescript").PrefixUnaryExpression =>
  ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken
const visitBinSmtCond = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  expr: import("typescript").BinaryExpression,
  neg: boolean,
  acc: Map<string, string[]>,
  visit: (e: import("typescript").Expression, n: boolean) => void
): void => {
  if (isConjOp(ts, expr.operatorToken.kind, neg)) {
    visit(expr.left, neg)
    visit(expr.right, neg)
    return
  }
  if (isDisjOp(ts, expr.operatorToken.kind, neg)) addDisjClause(ts, sf, expr, neg, acc)
}
const visitSmtCondNode = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  expr: import("typescript").Expression,
  neg: boolean,
  acc: Map<string, string[]>,
  visit: (e: import("typescript").Expression, n: boolean) => void
): void => {
  if (ts.isBinaryExpression(expr)) return visitBinSmtCond(ts, sf, expr, neg, acc, visit)
  const s = extractSingleSmtClause(ts, sf, expr, neg)
  if (s !== undefined) addClause(acc, s[0], s[1])
}
/** Collect sound SMT-LIB2 string guard clauses guaranteed for each key expression when `cond` holds. */
export const collectSmtGuardClausesFromCond = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  cond: import("typescript").Expression,
  negated: boolean
): Map<string, string[]> | undefined => {
  const acc = new Map<string, string[]>()
  const visit = (expr: import("typescript").Expression, neg: boolean): void => {
    if (ts.isParenthesizedExpression(expr)) return visit(expr.expression, neg)
    if (isNotExpr(ts, expr)) return visit(expr.operand, !neg)
    visitSmtCondNode(ts, sf, expr, neg, acc, visit)
  }
  visit(cond, negated)
  return acc.size > 0 ? acc : undefined
}
const replaceAllGuard = (ts: TsModule, pat: import("typescript").Expression, repText: string): string | undefined =>
  isStrLitNode(ts, pat) && pat.text.length > 0 && !repText.includes(pat.text) ? `(not (str.contains k "${escapeSmtString(pat.text)}"))` : undefined
const isNegatedClassBody = (body: string): boolean => body.startsWith("[^") && body.endsWith("]")
const isGlobalCaseSensitive = (flags: string): boolean => flags.includes("g") && !flags.includes("i")
const negatedGlobalClass = (text: string): string | undefined => {
  const slash = text.lastIndexOf("/")
  if (slash <= 0) return undefined
  const body = text.slice(1, slash)
  return isGlobalCaseSensitive(text.slice(slash + 1)) && isNegatedClassBody(body) ? `[${body.slice(2)}` : undefined
}
const isEmptyRegexLit = (ts: TsModule, pat: import("typescript").Expression, repText: string): pat is import("typescript").RegularExpressionLiteral =>
  repText.length === 0 && ts.isRegularExpressionLiteral(pat)
const replaceRegexGuard = (ts: TsModule, pat: import("typescript").Expression, repText: string): string | undefined => {
  const cls = isEmptyRegexLit(ts, pat, repText) ? negatedGlobalClass(pat.text) : undefined
  const inner = cls !== undefined ? compileRegexToSmtRe(cls) : undefined
  return inner === undefined ? undefined : `(str.in_re k (re.* ${inner}))`
}
const isReplaceMethod = (m: string): boolean => m === "replace" || m === "replaceAll"
const isNonEmptyStrLit = (ts: TsModule, e: import("typescript").Expression | undefined): e is import("typescript").StringLiteralLike => isStrLitNode(ts, e)
const isValidReplaceArgs = (
  ts: TsModule,
  m: string,
  pat: import("typescript").Expression | undefined,
  rep: import("typescript").Expression | undefined
): rep is import("typescript").StringLiteralLike => isReplaceMethod(m) && pat !== undefined && isNonEmptyStrLit(ts, rep)
const extractReplaceFromCall = (ts: TsModule, expr: import("typescript").CallExpression): string | undefined => {
  const m = ts.isPropertyAccessExpression(expr.expression) ? expr.expression.name.text : ""
  const pat = expr.arguments[0],
    rep = expr.arguments[1]
  return !isValidReplaceArgs(ts, m, pat, rep) ? undefined : m === "replaceAll" ? replaceAllGuard(ts, pat!, rep.text) : replaceRegexGuard(ts, pat!, rep.text)
}
/** Extract sound SMT-LIB2 string guard clauses produced by a `.replace(...)` / `.replaceAll(...)` initializer. */
export const extractReplaceGuardClause = (ts: TsModule, rawExpr: import("typescript").Expression): string | undefined => {
  const expr = unwrapExpr(ts, rawExpr)
  return ts.isCallExpression(expr) ? extractReplaceFromCall(ts, expr) : undefined
}
/** Extract a counterexample string for `k` from a Z3 model, if present. */
export const extractBypassKeyFromModel = (model: string | undefined): string | undefined =>
  model?.match(/\(define-fun\s+k\s+\(\)\s+String\s+"((?:""|[^"])*)"\)/)?.[1]?.replaceAll('""', '"')
const buildGuardZ3Opts = (opts: { readonly cache?: VcCache; readonly z3Path?: string; readonly smtTimeoutMs?: number }) => ({
  logic: "ALL",
  ruleId: "core/proto-clobber",
  ...(opts.smtTimeoutMs !== undefined ? { timeoutMs: opts.smtTimeoutMs } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
})
/** Run Z3 `QF_S`/`ALL` to prove or refute whether string guard clauses block dangerous prototype keys. */
export const solveGuardWithZ3 = async (
  excluded: ReadonlySet<string>,
  extraClauses: readonly string[],
  memo: Map<string, SmtRunResult>,
  opts: import("./portable").ProtoClobberOptions
): Promise<SmtRunResult> => {
  const smt2 = buildGuardSmt2(excluded, extraClauses),
    hit = memo.get(smt2)
  if (hit !== undefined) return hit
  if (!opts.solve) throw new Error("Missing SMT provider for a queued object-flow obligation")
  const res = await opts.solve(smt2, { ...buildGuardZ3Opts(opts), signal: opts.signal })
  memo.set(smt2, res)
  return res
}
