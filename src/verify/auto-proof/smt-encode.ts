// SMT-LIB2 QF_LIA encoding, constant/NaN folding, and human counterexample formatting for auto-proof.
import { unwrapExpr, type TsExpression, type TsModule } from "../ast-utils"
import type { VcCache } from "../cache"
import { sanitizeSolverCounterexample } from "../counterexample-human"
import { runZ3Smt2 } from "../smt"
import { MAX_SAFE_INT, MIN_SAFE_INT, type AutoProofRuleId, type FunctionSummary } from "./types"

export interface SmtEnv {
  readonly vars: Set<string>
  readonly rev: Map<string, string>
  readonly lengths: Set<string>
}

export const symKey = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) {
    const b = symKey(ts, u.expression)
    return b !== undefined ? `${b}.${u.name.text}` : undefined
  }
  return undefined
}

export const toSmtSym = (raw: string): string => `sp_${raw.replaceAll(".", "__").replace(/[^A-Za-z0-9_]/g, "_")}`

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

export const exprToSmt = (ts: TsModule, expr: TsExpression, env: SmtEnv): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    if (!Number.isInteger(n) || !Number.isFinite(n)) return undefined
    return n < 0 ? `(- ${Math.abs(n)})` : String(n)
  }
  if (u.kind === ts.SyntaxKind.TrueKeyword) return "true"
  if (u.kind === ts.SyntaxKind.FalseKeyword) return "false"
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = exprToSmt(ts, u.operand, env)
    if (inner === undefined) return undefined
    if (u.operator === ts.SyntaxKind.MinusToken) return `(- ${inner})`
    if (u.operator === ts.SyntaxKind.ExclamationToken && (inner.startsWith("(") || inner === "true" || inner === "false")) return `(not ${inner})`
    return undefined
  }
  const key = symKey(ts, u)
  if (key !== undefined && key !== "undefined" && key !== "NaN" && key !== "Infinity") {
    const smt = toSmtSym(key)
    env.vars.add(smt)
    env.rev.set(smt, key)
    if (key.endsWith(".length") || key.endsWith(".size")) env.lengths.add(smt)
    return smt
  }
  if (ts.isBinaryExpression(u)) {
    const op = binSmtOp(ts, u.operatorToken.kind)
    const l = op !== undefined ? exprToSmt(ts, u.left, env) : undefined
    const r = op !== undefined ? exprToSmt(ts, u.right, env) : undefined
    return op !== undefined && l !== undefined && r !== undefined ? `(${op} ${l} ${r})` : undefined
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

export const isPredFormula = (f: string | undefined): f is string => f !== undefined && (f.includes("<") || f.includes(">") || f.includes("=") || f.includes("distinct"))

export const formatCounterexampleHuman = (model: string | undefined, rev: ReadonlyMap<string, string>): string | undefined => {
  if (model === undefined) return undefined
  const out: string[] = []
  const re = /\(define-fun\s+(sp_[A-Za-z0-9_]+)\s+\(\)\s+(?:Int|Bool|Real)\s+(\(-\s*\d+\)|-?\d+|true|false)\)/g
  let m: RegExpExecArray | null
  while ((m = re.exec(model)) !== null && out.length < 4) {
    const smt = m[1] ?? ""
    const val = (m[2] ?? "").replace(/\(\s*-\s*(\d+)\s*\)/, "-$1")
    out.push(`${rev.get(smt) ?? smt.replace(/^sp_/, "").replaceAll("__", ".")} = ${val}`)
  }
  return out.length > 0 ? out.join(", ") : sanitizeSolverCounterexample(model)
}

export const buildSmtQuery = (
  conds: readonly string[],
  vars: ReadonlyMap<string, string>,
  lengths: ReadonlySet<string>,
  extra?: { readonly f: string; readonly env: SmtEnv }
): string => {
  const vMap = new Map(vars)
  const lSet = new Set(lengths)
  if (extra !== undefined) {
    for (const v of extra.env.vars) vMap.set(v, extra.env.rev.get(v) ?? v)
    for (const l of extra.env.lengths) lSet.add(l)
  }
  return [
    "(set-logic QF_LIA)",
    ...[...vMap.keys()].map((v) => `(declare-const ${v} Int)`),
    ...[...lSet].map((l) => `(assert (>= ${l} 0))`),
    ...conds.map((c) => `(assert ${c})`),
    ...(extra !== undefined ? [`(assert ${extra.f})`] : []),
    "(check-sat)",
  ].join("\n")
}

export const runAutoProofSmt = async (
  opts: {
    readonly skipSmt: boolean
    readonly smtTimeoutMs: number
    readonly cache?: VcCache
    readonly signal?: AbortSignal
  },
  ruleId: AutoProofRuleId,
  smt2: string,
  rev: ReadonlyMap<string, string>
): Promise<{ readonly status: "unsat" | "sat" | "unknown" | "timeout" | "unavailable"; readonly humanCe: string | undefined }> => {
  if (opts.skipSmt || opts.signal?.aborted) return { status: "unknown", humanCe: undefined }
  const res = await runZ3Smt2(smt2, {
    logic: "QF_LIA",
    timeoutMs: opts.smtTimeoutMs,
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
  if (ts.isIdentifier(u)) return u.text === "NaN" ? Number.NaN : consts.get(u.text)
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = evalConstExpr(ts, u.operand, consts, summaries)
    if (typeof inner === "number") return u.operator === ts.SyntaxKind.MinusToken ? -inner : u.operator === ts.SyntaxKind.PlusToken ? inner : undefined
  }
  if (ts.isCallExpression(u)) {
    if (ts.isIdentifier(u.expression)) return summaries.get(u.expression.text)?.constantReturn
    if (u.expression.getText() === "Math.pow" && u.arguments.length === 2) {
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
    const isArith = op === ts.SyntaxKind.PlusToken || op === ts.SyntaxKind.MinusToken || op === ts.SyntaxKind.AsteriskToken || op === ts.SyntaxKind.SlashToken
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
    if ((fn === "parseInt" || fn === "parseFloat") && ts.isStringLiteral(a)) {
      const parsed = fn === "parseInt" ? Number.parseInt(a.text, 10) : Number.parseFloat(a.text)
      if (Number.isNaN(parsed)) return `\`${fn}(${JSON.stringify(a.text)})\` always produces NaN`
    }
    if (fn === "Math.sqrt" || fn === "Math.log") {
      const v = evalConstExpr(ts, u.arguments[0]!, consts, summaries)
      if (typeof v === "number" && v < 0) return `\`${fn}(${v})\` always produces NaN`
    }
  }
  return undefined
}
