// Scalar SMT expression encoder. Production IEEE-754 obligations use float-terms.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode } from "../ast-utils"
import { encodeBitShiftSmt, formatIntLit, formatRealLit } from "./smt-numbers"

export type SmtSort = "Int" | "Real" | "Bool"

export interface SmtEnv {
  readonly vars: Set<string>
  readonly rev: Map<string, string>
  readonly lengths: Set<string>
  readonly types: Map<string, SmtSort>
  readonly extraAsserts: string[]
  readonly knownCollections?: ReadonlySet<string>
  readonly knownTypes?: ReadonlyMap<string, SmtSort>
  readonly numBounds?: ReadonlyMap<string, { readonly min?: number; readonly max?: number }>
}

export const createSmtEnv = (
  knownCollections?: ReadonlySet<string>,
  knownTypes?: ReadonlyMap<string, SmtSort>,
  numBounds?: ReadonlyMap<string, { readonly min?: number; readonly max?: number }>
): SmtEnv => ({
  vars: new Set(),
  rev: new Map(),
  lengths: new Set(),
  types: new Map(),
  extraAsserts: [],
  ...(knownCollections !== undefined ? { knownCollections } : {}),
  ...(knownTypes !== undefined ? { knownTypes } : {}),
  ...(numBounds !== undefined ? { numBounds } : {}),
})

export const symKey = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) {
    const b = symKey(ts, u.expression)
    return b !== undefined ? `${b}.${u.name.text}` : undefined
  }
  return undefined
}

export const isOptionalChain = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isPropertyAccessExpression(u)) return u.questionDotToken !== undefined || isOptionalChain(ts, u.expression)
  if (ts.isElementAccessExpression(u)) return u.questionDotToken !== undefined || isOptionalChain(ts, u.expression)
  if (ts.isCallExpression(u)) return u.questionDotToken !== undefined || isOptionalChain(ts, u.expression)
  return false
}

/** Injective SMT symbol encoding so `a__b` and `a.b` and `a_dot_b` never collide. */
export const toSmtSym = (raw: string): string =>
  `sp_${raw
    .replaceAll("_", "__")
    .replaceAll(".", "_dot_")
    .replace(/[^A-Za-z0-9_]/g, (ch) => `_x${ch.charCodeAt(0).toString(16)}_`)}`

/** Canonicalize an AST expression key by removing comments and non-essential whitespace. */
export const canonKey = (node: TsNode): string =>
  node
    .getText()
    .replace(/\/\*[\s\S]*?\*\/|\/\/[^\n]*/g, "")
    .replace(/\s+/g, " ")
    .replace(/\s*([()[\]{}.,;:+\-*/%<>=!&|?^~])\s*/g, "$1")
    .trim()

const binSmtOp = (ts: TsModule, k: number): string | undefined => {
  if (k === ts.SyntaxKind.PlusToken) return "+"
  if (k === ts.SyntaxKind.MinusToken) return "-"
  if (k === ts.SyntaxKind.AsteriskToken) return "*"
  if (k === ts.SyntaxKind.LessThanToken) return "<"
  if (k === ts.SyntaxKind.LessThanEqualsToken) return "<="
  if (k === ts.SyntaxKind.GreaterThanToken) return ">"
  if (k === ts.SyntaxKind.GreaterThanEqualsToken) return ">="
  if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return "="
  if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) return "distinct"
  if (k === ts.SyntaxKind.AmpersandAmpersandToken) return "and"
  if (k === ts.SyntaxKind.BarBarToken) return "or"
  return undefined
}

const isBoolLikeSmt = (f: string | undefined): boolean => f === "true" || f === "false" || (f !== undefined && /^\((?:not|and|or|<|<=|>|>=|=|distinct)(?:\s|$)/.test(f))

const INDEX_SEARCH_SET = new Set(["indexOf", "lastIndexOf", "findIndex", "findLastIndex", "search"])
const SHRINK_LEN_METHODS = new Set(["filter", "slice", "splice", "match", "flat", "flatMap", "map"])

const ensureIntVar = (env: SmtEnv, raw: string, nonNeg = false): string => {
  const smt = toSmtSym(raw)
  env.vars.add(smt)
  env.rev.set(smt, raw)
  if (!env.types.has(smt)) env.types.set(smt, "Int")
  if (nonNeg) env.lengths.add(smt)
  return smt
}

const numericBoundsOf = (ts: TsModule, expr: TsExpression, env: SmtEnv): { readonly min?: number; readonly max?: number } | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    return Number.isFinite(n) ? { min: n, max: n } : undefined
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(unwrapExpr(ts, u.operand))) {
    const n = -Number((unwrapExpr(ts, u.operand) as import("../../lang/ts").NumericLiteral).text)
    return Number.isFinite(n) ? { min: n, max: n } : undefined
  }
  const k = symKey(ts, u)
  if (k !== undefined) {
    const b = env.numBounds?.get(k)
    if (b !== undefined) return b
    if (k.endsWith(".length") || k.endsWith(".size")) {
      const base = k.slice(0, k.endsWith(".length") ? -7 : -5)
      if (env.knownCollections?.has(base)) return { min: 0 }
    }
  }
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    const l = numericBoundsOf(ts, u.left, env)
    const r = numericBoundsOf(ts, u.right, env)
    if (l?.min !== undefined && r?.min !== undefined) {
      return { min: l.min + r.min, ...(l.max !== undefined && r.max !== undefined ? { max: l.max + r.max } : {}) }
    }
  }
  return undefined
}

const evalSmallInt = (ts: TsModule, expr: TsExpression): number | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    return Number.isFinite(n) && Number.isInteger(n) ? n : undefined
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken) {
    const inner = evalSmallInt(ts, u.operand)
    return inner !== undefined ? -inner : undefined
  }
  return undefined
}

const callToSmt = (ts: TsModule, u: import("../../lang/ts").CallExpression, env: SmtEnv): string | undefined => {
  if (!ts.isPropertyAccessExpression(u.expression)) return undefined
  const m = u.expression.name.text
  const recvText = u.expression.expression.getText()
  if (recvText === "Math") {
    if ((m === "floor" || m === "trunc") && u.arguments.length === 1) {
      const inner = unwrapExpr(ts, u.arguments[0]!)
      if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.SlashToken) {
        const den = evalSmallInt(ts, inner.right)
        if (den !== undefined && den >= 1) {
          const denStr = formatIntLit(den)
          const nSmt = exprToSmt(ts, inner.left, env)
          if (denStr === undefined || nSmt === undefined || env.types.get(nSmt) === "Real") return undefined
          if (m === "floor") return `(div ${nSmt} ${denStr})`
          const b = numericBoundsOf(ts, inner.left, env)
          if (b?.min !== undefined && b.min >= 0) return `(div ${nSmt} ${denStr})`
          return `(ite (>= ${nSmt} 0) (div ${nSmt} ${denStr}) (- (div (- ${nSmt}) ${denStr})))`
        }
      }
      return undefined
    }
    if (m === "abs" && u.arguments.length === 1) {
      const a = exprToSmt(ts, u.arguments[0]!, env)
      return a !== undefined ? `(ite (>= ${a} 0) ${a} (- ${a}))` : undefined
    }
    if ((m === "max" || m === "min") && u.arguments.length >= 2) {
      let acc = exprToSmt(ts, u.arguments[0]!, env)
      if (acc === undefined) return undefined
      const cmp = m === "max" ? ">=" : "<="
      for (let i = 1; i < u.arguments.length; i += 1) {
        const next = exprToSmt(ts, u.arguments[i]!, env)
        if (next === undefined) return undefined
        acc = `(ite (${cmp} ${acc} ${next}) ${acc} ${next})`
      }
      return acc
    }
  }
  if (INDEX_SEARCH_SET.has(m)) {
    const raw = canonKey(u)
    const smt = ensureIntVar(env, raw, false)
    env.extraAsserts.push(`(>= ${smt} (- 1))`)
    const recvKey = symKey(ts, u.expression.expression)
    if (recvKey !== undefined) {
      const lenSmt = ensureIntVar(env, `${recvKey}.length`, true)
      env.extraAsserts.push(`(< ${smt} ${lenSmt})`)
    }
    return smt
  }
  return undefined
}

export const exprToSmt = (ts: TsModule, expr: TsExpression, env: SmtEnv): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    if (!Number.isFinite(n)) return undefined
    return Number.isInteger(n) ? formatIntLit(n) : formatRealLit(n)
  }
  if (u.kind === ts.SyntaxKind.TrueKeyword) return "true"
  if (u.kind === ts.SyntaxKind.FalseKeyword) return "false"
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = exprToSmt(ts, u.operand, env)
    if (inner === undefined) return undefined
    if (u.operator === ts.SyntaxKind.MinusToken) return `(- ${inner})`
    if (u.operator === ts.SyntaxKind.ExclamationToken) {
      if (env.vars.has(inner)) {
        const t = env.types.get(inner)
        if (t === "Bool" || env.knownTypes?.get(inner) === "Bool") {
          env.types.set(inner, "Bool")
          return `(not ${inner})`
        }
        return undefined
      }
      return isBoolLikeSmt(inner) ? `(not ${inner})` : undefined
    }
    return undefined
  }
  if (ts.isCallExpression(u)) return callToSmt(ts, u, env)
  if (ts.isPropertyAccessExpression(u) && u.name.text === "length") {
    const obj = unwrapExpr(ts, u.expression)
    if (ts.isCallExpression(obj) && ts.isPropertyAccessExpression(obj.expression)) {
      const m = obj.expression.name.text
      if (m === "split") {
        const smt = ensureIntVar(env, canonKey(u), true)
        env.extraAsserts.push(`(>= ${smt} 1)`)
        return smt
      }
      if (SHRINK_LEN_METHODS.has(m)) return ensureIntVar(env, canonKey(u), true)
    }
  }
  const key = symKey(ts, u)
  if (key !== undefined && key !== "undefined" && key !== "NaN" && key !== "Infinity") {
    const smt = toSmtSym(key)
    env.vars.add(smt)
    env.rev.set(smt, key)
    const known = env.knownTypes?.get(smt)
    if (known !== undefined && !env.types.has(smt)) env.types.set(smt, known)
    if ((key.endsWith(".length") || key.endsWith(".size")) && env.knownCollections !== undefined) {
      const suffixLen = key.endsWith(".length") ? 7 : 5
      const base = key.slice(0, -suffixLen)
      if (env.knownCollections.has(base)) {
        env.lengths.add(smt)
        env.types.set(smt, "Int")
      }
    }
    return smt
  }
  if (ts.isBinaryExpression(u)) {
    const kind = u.operatorToken.kind
    if (kind === ts.SyntaxKind.BarToken && evalSmallInt(ts, u.right) === 0) {
      const inner = unwrapExpr(ts, u.left)
      if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.SlashToken) {
        const den = evalSmallInt(ts, inner.right)
        if (den !== undefined && den >= 1) {
          const denStr = formatIntLit(den)
          const nSmt = exprToSmt(ts, inner.left, env)
          if (denStr === undefined || nSmt === undefined || env.types.get(nSmt) === "Real") return undefined
          const b = numericBoundsOf(ts, inner.left, env)
          if (b?.min !== undefined && b.min >= 0) return `(div ${nSmt} ${denStr})`
          return `(ite (>= ${nSmt} 0) (div ${nSmt} ${denStr}) (- (div (- ${nSmt}) ${denStr})))`
        }
      }
      return undefined
    }
    if (kind === ts.SyntaxKind.GreaterThanGreaterThanToken || kind === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken) {
      const shift = evalSmallInt(ts, u.right)
      if (shift !== undefined && shift >= 0 && shift <= 31) {
        const nSmt = exprToSmt(ts, u.left, env)
        if (nSmt === undefined || env.types.get(nSmt) === "Real") return undefined
        const b = numericBoundsOf(ts, u.left, env)
        const unsigned = kind === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken
        return encodeBitShiftSmt(nSmt, shift, unsigned, b)
      }
      return undefined
    }
    if (kind === ts.SyntaxKind.QuestionQuestionToken) {
      const l = exprToSmt(ts, u.left, env)
      const r = exprToSmt(ts, u.right, env)
      if (l === undefined || r === undefined) return undefined
      if (env.types.get(l) === "Bool" || env.types.get(r) === "Bool") return undefined
      const tmp = ensureIntVar(env, canonKey(u), false)
      env.extraAsserts.push(`(or (= ${tmp} ${l}) (= ${tmp} ${r}))`)
      return tmp
    }
    const op = binSmtOp(ts, kind)
    if (op === undefined) return undefined
    let l = exprToSmt(ts, u.left, env)
    let r = exprToSmt(ts, u.right, env)
    if (l === undefined || r === undefined) return undefined
    if (op === "and" || op === "or") {
      if (env.vars.has(l) && env.knownTypes?.get(l) === "Bool") env.types.set(l, "Bool")
      if (env.vars.has(r) && env.knownTypes?.get(r) === "Bool") env.types.set(r, "Bool")
      const lBool = isBoolLikeSmt(l) || env.types.get(l) === "Bool"
      const rBool = isBoolLikeSmt(r) || env.types.get(r) === "Bool"
      if (op === "or" && !lBool && !rBool && env.types.get(l) !== "Real" && env.types.get(r) !== "Real") {
        return `(ite (distinct ${l} 0) ${l} ${r})`
      }
      if (!lBool || !rBool) return undefined
    } else if (op === "=" || op === "distinct") {
      const lIsBool = isBoolLikeSmt(l) || env.types.get(l) === "Bool"
      const rIsBool = isBoolLikeSmt(r) || env.types.get(r) === "Bool"
      if (lIsBool && env.vars.has(r) && env.types.get(r) === undefined) env.types.set(r, "Bool")
      else if (rIsBool && env.vars.has(l) && env.types.get(l) === undefined) env.types.set(l, "Bool")
      else if (lIsBool !== rIsBool) return undefined
    } else {
      if (env.types.get(l) === "Bool" || env.types.get(r) === "Bool") return undefined
      const promoteIntToReal = (s: string): string => {
        if (/^\d+$/.test(s)) return `${s}.0`
        const neg = /^\(-\s+(\d+)\)$/.exec(s)
        if (neg?.[1] !== undefined) return `(- ${neg[1]}.0)`
        if (/^-\d+$/.test(s)) return `(- ${s.slice(1)}.0)`
        return s
      }
      if (env.types.get(l) === "Real" || env.types.get(r) === "Real" || /\d+\.\d+/.test(l) || /\d+\.\d+/.test(r)) {
        if (env.vars.has(l)) env.types.set(l, "Real")
        if (env.vars.has(r)) env.types.set(r, "Real")
        l = promoteIntToReal(l)
        r = promoteIntToReal(r)
      }
    }
    return `(${op} ${l} ${r})`
  }
  return undefined
}

export { encodeBitShiftSmt, formatIntLit, formatRealLit } from "./smt-numbers"
