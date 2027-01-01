// SMT-LIB2 QF_LIA/QF_LIRA encoding, constant/NaN folding, and human counterexample formatting for auto-proof.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode } from "../ast-utils"
import type { VcCache } from "../cache"
import { sanitizeSolverCounterexample } from "../counterexample-human"
import { runZ3Smt2 } from "../smt"
import { MAX_SAFE_INT, MIN_SAFE_INT, type AutoProofRuleId, type FunctionSummary } from "./types"

export type SmtSort = "Int" | "Real" | "Bool"

export interface SmtEnv {
  readonly vars: Set<string>
  readonly rev: Map<string, string>
  readonly lengths: Set<string>
  readonly types: Map<string, SmtSort>
  readonly knownCollections?: ReadonlySet<string>
  readonly knownTypes?: ReadonlyMap<string, SmtSort>
}

export const createSmtEnv = (knownCollections?: ReadonlySet<string>, knownTypes?: ReadonlyMap<string, SmtSort>): SmtEnv => ({
  vars: new Set(),
  rev: new Map(),
  lengths: new Set(),
  types: new Map(),
  ...(knownCollections !== undefined ? { knownCollections } : {}),
  ...(knownTypes !== undefined ? { knownTypes } : {}),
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

const decodeSmtSym = (smt: string): string => smt.replace(/^sp_/, "").replaceAll("_dot_", ".").replaceAll("__", "_")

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

const formatRealLit = (n: number): string => {
  const s = Number.isInteger(n) ? `${n}.0` : String(n)
  return s.startsWith("-") ? `(- ${s.slice(1)})` : s
}

export const exprToSmt = (ts: TsModule, expr: TsExpression, env: SmtEnv): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    if (!Number.isFinite(n)) return undefined
    if (!Number.isInteger(n)) return formatRealLit(n)
    return n < 0 ? `(- ${Math.abs(n)})` : String(n)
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
    const op = binSmtOp(ts, u.operatorToken.kind)
    if (op === undefined) return undefined
    let l = exprToSmt(ts, u.left, env)
    let r = exprToSmt(ts, u.right, env)
    if (l === undefined || r === undefined) return undefined
    if (op === "and" || op === "or") {
      if (env.vars.has(l) && env.knownTypes?.get(l) === "Bool") env.types.set(l, "Bool")
      if (env.vars.has(r) && env.knownTypes?.get(r) === "Bool") env.types.set(r, "Bool")
      const lBool = isBoolLikeSmt(l) || env.types.get(l) === "Bool"
      const rBool = isBoolLikeSmt(r) || env.types.get(r) === "Bool"
      if (!lBool || !rBool) return undefined
    } else if (op === "=" || op === "distinct") {
      const lIsBool = isBoolLikeSmt(l) || env.types.get(l) === "Bool"
      const rIsBool = isBoolLikeSmt(r) || env.types.get(r) === "Bool"
      if (lIsBool && env.vars.has(r) && env.types.get(r) === undefined) env.types.set(r, "Bool")
      else if (rIsBool && env.vars.has(l) && env.types.get(l) === undefined) env.types.set(l, "Bool")
      else if (lIsBool !== rIsBool) return undefined
    } else {
      if (env.types.get(l) === "Bool" || env.types.get(r) === "Bool") return undefined
      if (env.types.get(l) === "Real" || env.types.get(r) === "Real" || /\d+\.\d+/.test(l) || /\d+\.\d+/.test(r)) {
        if (env.vars.has(l)) env.types.set(l, "Real")
        if (env.vars.has(r)) env.types.set(r, "Real")
        if (/^-?\d+$/.test(l)) l = formatRealLit(Number(l))
        if (/^-?\d+$/.test(r)) r = formatRealLit(Number(r))
      }
    }
    return `(${op} ${l} ${r})`
  }
  return undefined
}

export const isPureSmt = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isCallExpression(u) || ts.isNewExpression(u) || ts.isAwaitExpression(u)) return false
  if (ts.isNumericLiteral(u) || u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return true
  if (ts.isIdentifier(u) || ts.isPropertyAccessExpression(u)) return symKey(ts, u) !== undefined
  if (ts.isPrefixUnaryExpression(u)) return isPureSmt(ts, u.operand)
  return ts.isBinaryExpression(u) && isPureSmt(ts, u.left) && isPureSmt(ts, u.right)
}

export const isPredFormula = (f: string | undefined): f is string =>
  f !== undefined &&
  (f === "true" ||
    f === "false" ||
    f.includes("<") ||
    f.includes(">") ||
    f.includes("=") ||
    f.includes("distinct") ||
    f.startsWith("(not ") ||
    f.startsWith("(and ") ||
    f.startsWith("(or "))

export const formatCounterexampleHuman = (model: string | undefined, rev: ReadonlyMap<string, string>): string | undefined => {
  if (model === undefined) return undefined
  const out: string[] = []
  const re = /\(define-fun\s+(sp_[A-Za-z0-9_]+)\s+\(\)\s+(?:Int|Bool|Real)\s+(\(-\s*(?:\d+(?:\.\d+)?|\(\/\s*\d+(?:\.\d+)?\s+\d+(?:\.\d+)?\))\)|-?\d+(?:\.\d+)?|true|false)\)/g
  let m: RegExpExecArray | null
  while ((m = re.exec(model)) !== null && out.length < 4) {
    const smt = m[1] ?? ""
    const rawVal = m[2] ?? ""
    const val = rawVal.replace(/\(\s*-\s*(\d+(?:\.\d+)?)\s*\)/, "-$1")
    out.push(`${rev.get(smt) ?? decodeSmtSym(smt)} = ${val}`)
  }
  return out.length > 0 ? out.join(", ") : sanitizeSolverCounterexample(model)
}

export const buildSmtQuery = (
  conds: readonly string[],
  vars: ReadonlyMap<string, string>,
  lengths: ReadonlySet<string>,
  extra?: { readonly f: string; readonly env: SmtEnv },
  types?: ReadonlyMap<string, SmtSort>
): string => {
  const vMap = new Map(vars)
  const lSet = new Set(lengths)
  const tMap = new Map(types)
  if (extra !== undefined) {
    for (const v of extra.env.vars) vMap.set(v, extra.env.rev.get(v) ?? v)
    for (const l of extra.env.lengths) lSet.add(l)
    for (const [k, s] of extra.env.types) {
      if (tMap.get(k) !== "Real") tMap.set(k, s)
    }
  }
  const hasReal = [...tMap.values()].includes("Real") || conds.some((c) => /\d+\.\d+/.test(c)) || (extra !== undefined && /\d+\.\d+/.test(extra.f))
  const logic = hasReal ? "QF_LIRA" : "QF_LIA"
  return [
    `(set-logic ${logic})`,
    ...[...vMap.keys()].map((v) => `(declare-const ${v} ${tMap.get(v) ?? "Int"})`),
    ...[...lSet].filter((l) => (tMap.get(l) ?? "Int") === "Int").map((l) => `(assert (>= ${l} 0))`),
    ...conds.map((c) => `(assert ${c})`),
    ...(extra !== undefined ? [`(assert ${extra.f})`] : []),
    "(check-sat)",
  ].join("\n")
}

export const runAutoProofSmt = async (
  opts: {
    readonly skipSmt: boolean
    readonly smtTimeoutMs?: number
    readonly cache?: VcCache
    readonly signal?: AbortSignal
  },
  ruleId: AutoProofRuleId,
  smt2: string,
  rev: ReadonlyMap<string, string>
): Promise<{ readonly status: "unsat" | "sat" | "unknown" | "timeout" | "unavailable"; readonly humanCe: string | undefined }> => {
  if (opts.skipSmt || opts.signal?.aborted) return { status: "unknown", humanCe: undefined }
  const logic = smt2.includes("QF_LIRA") ? "QF_LIRA" : "QF_LIA"
  const res = await runZ3Smt2(smt2, {
    logic,
    ...(opts.smtTimeoutMs !== undefined ? { timeoutMs: opts.smtTimeoutMs } : {}),
    ruleId,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  })
  return { status: res.status, humanCe: formatCounterexampleHuman(res.model, rev) }
}

export const isZeroVal = (v: unknown): boolean => typeof v === "number" && v === 0

export const evalConstExpr = (
  ts: TsModule,
  expr: TsExpression,
  consts: ReadonlyMap<string, number | string | boolean | null | undefined>,
  summaries: ReadonlyMap<string, FunctionSummary>
): number | string | boolean | null | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) return Number(u.text)
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return u.text
  if (u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return u.kind === ts.SyntaxKind.TrueKeyword
  if (u.kind === ts.SyntaxKind.NullKeyword) return null
  if (ts.isPropertyAccessExpression(u) && u.expression.getText() === "Number") {
    if (u.name.text === "MAX_SAFE_INTEGER") return MAX_SAFE_INT
    if (u.name.text === "MIN_SAFE_INTEGER") return MIN_SAFE_INT
  }
  if (ts.isIdentifier(u)) {
    if (u.text === "NaN") return Number.NaN
    if (u.text === "Infinity") return Number.POSITIVE_INFINITY
    return consts.get(u.text)
  }
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = evalConstExpr(ts, u.operand, consts, summaries)
    if (typeof inner === "number") return u.operator === ts.SyntaxKind.MinusToken ? -inner : u.operator === ts.SyntaxKind.PlusToken ? inner : undefined
    if (typeof inner === "boolean" && u.operator === ts.SyntaxKind.ExclamationToken) return !inner
  }
  if (ts.isCallExpression(u)) {
    if (ts.isIdentifier(u.expression)) return summaries.get(u.expression.text)?.constantReturn
    const fnText = u.expression.getText()
    if (fnText === "Math.pow" && u.arguments.length === 2) {
      const a = evalConstExpr(ts, u.arguments[0]!, consts, summaries)
      const b = evalConstExpr(ts, u.arguments[1]!, consts, summaries)
      if (typeof a === "number" && typeof b === "number") return a ** b
    }
  }
  if (ts.isBinaryExpression(u)) {
    const l = evalConstExpr(ts, u.left, consts, summaries)
    const r = evalConstExpr(ts, u.right, consts, summaries)
    if (typeof l === "number" && typeof r === "number") {
      const op = u.operatorToken.kind
      if (op === ts.SyntaxKind.PlusToken) return l + r
      if (op === ts.SyntaxKind.MinusToken) return l - r
      if (op === ts.SyntaxKind.AsteriskToken) return l * r
      if (op === ts.SyntaxKind.AsteriskAsteriskToken) return l ** r
      if (op === ts.SyntaxKind.SlashToken) return r === 0 ? undefined : l / r
      if (op === ts.SyntaxKind.PercentToken) return r === 0 ? undefined : l % r
    }
  }
  return undefined
}

export const getGuaranteedNanReason = (
  ts: TsModule,
  expr: TsExpression,
  consts: ReadonlyMap<string, number | string | boolean | null | undefined>,
  summaries: ReadonlyMap<string, FunctionSummary>
): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isBinaryExpression(u)) {
    const op = u.operatorToken.kind
    const l = evalConstExpr(ts, u.left, consts, summaries)
    const r = evalConstExpr(ts, u.right, consts, summaries)
    if ((op === ts.SyntaxKind.SlashToken || op === ts.SyntaxKind.PercentToken) && isZeroVal(l) && isZeroVal(r)) {
      return `\`${u.getText()}\` evaluates to NaN (0 / 0)`
    }
    if (typeof l === "number" && typeof r === "number") {
      if (op === ts.SyntaxKind.MinusToken && !Number.isFinite(l) && !Number.isFinite(r) && l === r) {
        return `\`${u.getText()}\` evaluates to NaN (Infinity - Infinity)`
      }
      if (op === ts.SyntaxKind.AsteriskToken && ((!Number.isFinite(l) && r === 0) || (l === 0 && !Number.isFinite(r)))) {
        return `\`${u.getText()}\` evaluates to NaN (0 * Infinity)`
      }
      if (op === ts.SyntaxKind.SlashToken && !Number.isFinite(l) && !Number.isFinite(r)) {
        return `\`${u.getText()}\` evaluates to NaN (Infinity / Infinity)`
      }
      if (op === ts.SyntaxKind.AsteriskAsteriskToken && Number.isNaN(l ** r)) {
        return `\`${u.getText()}\` always produces NaN`
      }
    }
    const isArith =
      op === ts.SyntaxKind.PlusToken ||
      op === ts.SyntaxKind.MinusToken ||
      op === ts.SyntaxKind.AsteriskToken ||
      op === ts.SyntaxKind.SlashToken ||
      op === ts.SyntaxKind.PercentToken
    if (isArith && ((typeof l === "number" && Number.isNaN(l)) || (typeof r === "number" && Number.isNaN(r)))) {
      return `arithmetic expression \`${u.getText()}\` propagates NaN`
    }
  }
  if (ts.isCallExpression(u) && u.arguments.length >= 1) {
    const fn = u.expression.getText()
    const a = unwrapExpr(ts, u.arguments[0]!)
    if (fn === "Number" && ts.isStringLiteral(a) && a.text.trim().length > 0 && Number.isNaN(Number(a.text))) {
      return `\`Number(${JSON.stringify(a.text)})\` always produces NaN`
    }
    if (fn === "parseInt" && ts.isStringLiteral(a)) {
      const radixRaw = u.arguments.length >= 2 ? evalConstExpr(ts, u.arguments[1]!, consts, summaries) : 10
      const radix = typeof radixRaw === "number" ? radixRaw : 10
      const parsed = Number.parseInt(a.text, radix)
      if (Number.isNaN(parsed)) return `\`parseInt(${JSON.stringify(a.text)}${u.arguments.length >= 2 ? `, ${radix}` : ""})\` always produces NaN`
    }
    if (fn === "parseFloat" && ts.isStringLiteral(a) && Number.isNaN(Number.parseFloat(a.text))) {
      return `\`parseFloat(${JSON.stringify(a.text)})\` always produces NaN`
    }
    const v = evalConstExpr(ts, u.arguments[0]!, consts, summaries)
    if (typeof v === "number") {
      if ((fn === "Math.sqrt" || fn === "Math.log" || fn === "Math.log10" || fn === "Math.log2") && v < 0) {
        return `\`${fn}(${v})\` always produces NaN`
      }
      if ((fn === "Math.acos" || fn === "Math.asin") && Math.abs(v) > 1) {
        return `\`${fn}(${v})\` always produces NaN`
      }
      if (fn === "Math.acosh" && v < 1) {
        return `\`${fn}(${v})\` always produces NaN`
      }
      if (fn === "Math.atanh" && Math.abs(v) >= 1) {
        return `\`${fn}(${v})\` always produces NaN`
      }
      if (fn === "Math.pow" && u.arguments.length === 2) {
        const exp = evalConstExpr(ts, u.arguments[1]!, consts, summaries)
        if (typeof exp === "number" && Number.isNaN(v ** exp)) {
          return `\`Math.pow(${v}, ${exp})\` always produces NaN`
        }
      }
    }
  }
  return undefined
}
