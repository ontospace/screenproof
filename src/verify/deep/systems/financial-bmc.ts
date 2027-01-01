// Financial conservation, display-vs-payload TOCTOU, idempotency key stability, and CRDT/undo Z3 verifier.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { checkCrdtMerge } from "./financial-crdt"
import { escRe, FINANCIAL_TRUST_BOUNDARY as TRUST_BOUNDARY, formatReal, hasVarConflict, isRetWithExpr, makeSmtVars, type LoweredSmt, type SmtVars } from "./financial-helpers"

export interface FinancialBmcInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export type FinancialBmcFindingCode =
  | "financial-negative-total"
  | "financial-display-payload-toctou"
  | "financial-float-arithmetic"
  | "checkout-non-stable-idempotency-key"
  | "crdt-merge-non-commutative"
  | "reducer-lossy-undo"

export interface FinancialBmcFinding {
  readonly code: FinancialBmcFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly subject: string
  readonly message: string
  readonly counterexample?: string
}

export interface FinancialBmcReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checked?: boolean
  readonly findings: readonly FinancialBmcFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const MONEY_NAME = /(total|subtotal|price|amount|discount|coupon|charge|fee|tax|balance|cost|cents)/i
const STRONG_MONEY_NAME = /(subtotal|price|discount|coupon|fee|tax|cents|invoice|escrow|ledger|wallet|payment|usd|eur|gbp)/i
const MONEY_CONTEXT_RE =
  /\b(?:currency|price|pricing|cents?|usd|eur|gbp|jpy|cad|aud|fees?|tax(?:es)?|invoice|escrow|ledger|wallet|payment|checkout|cart|subtotal|discount|coupon|billing|stripe|refund|payout|salary|revenue|costPer\w+)\b/i
const NON_MONEY_NAME = /(?:glow|alpha|opacity|luminance|brightness|offset|index|slot|angle|radius|scale|progress|duration|elapsed|count|frame|pixel|width|height)/i
const NON_MONEY_PATH_RE = /(?:^|[/\\])(?:scene|renderer|shaders?|three|webgl|canvas|animation|particles?)(?:[/\\]|[-_.])/i
const PCT_NAME = /(pct|percent|rate|ratio|discountPct|percentOff)/i
const SUBMIT_NAME = /(submit|checkout|pay|charge|purchase|placeOrder|onSubmit|handleSubmit)/i

const isBoolSyntax = (ts: TsModule, e: TsExpression): boolean =>
  e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword || (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken)

const lowerExprToSmt = (
  ts: TsModule,
  sf: TsSourceFile,
  expr: TsExpression,
  env: ReadonlyMap<string, TsExpression>,
  vars: SmtVars,
  depth = 0,
  mode: "Real" | "Bool" = "Real"
): LoweredSmt | undefined => {
  if (depth > 8) return undefined
  if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
    return lowerExprToSmt(ts, sf, expr.expression, env, vars, depth + 1, mode)
  }
  if (expr.kind === ts.SyntaxKind.TrueKeyword) return mode === "Bool" ? { smt: "true", sort: "Bool" } : undefined
  if (expr.kind === ts.SyntaxKind.FalseKeyword) return mode === "Bool" ? { smt: "false", sort: "Bool" } : undefined
  if (ts.isNumericLiteral(expr)) {
    const n = Number(expr.text)
    return mode === "Bool" ? { smt: n !== 0 ? "true" : "false", sort: "Bool" } : { smt: formatReal(n), sort: "Real" }
  }
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
    const inner = lowerExprToSmt(ts, sf, expr.operand, env, vars, depth + 1, "Bool")
    return inner && mode === "Bool" ? { smt: `(not ${inner.smt})`, sort: "Bool" } : undefined
  }
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.MinusToken && mode === "Real") {
    const inner = lowerExprToSmt(ts, sf, expr.operand, env, vars, depth + 1, "Real")
    return inner ? { smt: `(- ${inner.smt})`, sort: "Real" } : undefined
  }
  if (ts.isIdentifier(expr) || ts.isPropertyAccessExpression(expr)) {
    const name = ts.isIdentifier(expr) ? expr.text : expr.getText(sf).replaceAll(".", "_")
    if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(name)) return undefined
    const bound = ts.isIdentifier(expr) ? env.get(name) : undefined
    if (bound) return lowerExprToSmt(ts, sf, bound, env, vars, depth + 1, mode)
    if (mode === "Bool") {
      if (vars.real.has(name)) return { smt: `(not (= ${name} 0.0))`, sort: "Bool" }
      vars.bool.add(name)
      return { smt: name, sort: "Bool" }
    }
    if (vars.bool.has(name)) return undefined
    vars.real.add(name)
    return { smt: name, sort: "Real" }
  }
  if (ts.isBinaryExpression(expr)) {
    const k = expr.operatorToken.kind
    if (k === ts.SyntaxKind.AmpersandAmpersandToken || k === ts.SyntaxKind.BarBarToken) {
      if (mode !== "Bool") return undefined
      const l = lowerExprToSmt(ts, sf, expr.left, env, vars, depth + 1, "Bool")
      const r = lowerExprToSmt(ts, sf, expr.right, env, vars, depth + 1, "Bool")
      return l && r ? { smt: `(${k === ts.SyntaxKind.AmpersandAmpersandToken ? "and" : "or"} ${l.smt} ${r.smt})`, sort: "Bool" } : undefined
    }
    const isEq =
      k === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      k === ts.SyntaxKind.EqualsEqualsToken ||
      k === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
      k === ts.SyntaxKind.ExclamationEqualsToken
    const operandMode: "Real" | "Bool" = isEq && (isBoolSyntax(ts, expr.left) || isBoolSyntax(ts, expr.right)) ? "Bool" : "Real"
    const l = lowerExprToSmt(ts, sf, expr.left, env, vars, depth + 1, operandMode),
      r = lowerExprToSmt(ts, sf, expr.right, env, vars, depth + 1, operandMode)
    if (!l || !r) return undefined
    const arithOp =
      k === ts.SyntaxKind.PlusToken ? "+" : k === ts.SyntaxKind.MinusToken ? "-" : k === ts.SyntaxKind.AsteriskToken ? "*" : k === ts.SyntaxKind.SlashToken ? "/" : undefined
    if (arithOp !== undefined)
      return mode === "Bool" ? { smt: `(not (= (${arithOp} ${l.smt} ${r.smt}) 0.0))`, sort: "Bool" } : { smt: `(${arithOp} ${l.smt} ${r.smt})`, sort: "Real" }
    if (mode !== "Bool") return undefined
    const cmp =
      k === ts.SyntaxKind.GreaterThanToken
        ? ">"
        : k === ts.SyntaxKind.GreaterThanEqualsToken
          ? ">="
          : k === ts.SyntaxKind.LessThanToken
            ? "<"
            : k === ts.SyntaxKind.LessThanEqualsToken
              ? "<="
              : undefined
    if (cmp) return { smt: `(${cmp} ${l.smt} ${r.smt})`, sort: "Bool" }
    if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return { smt: `(= ${l.smt} ${r.smt})`, sort: "Bool" }
    if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) return { smt: `(not (= ${l.smt} ${r.smt}))`, sort: "Bool" }
    return undefined
  }
  if (ts.isConditionalExpression(expr)) {
    const c = lowerExprToSmt(ts, sf, expr.condition, env, vars, depth + 1, "Bool")
    const t = lowerExprToSmt(ts, sf, expr.whenTrue, env, vars, depth + 1, mode)
    const e = lowerExprToSmt(ts, sf, expr.whenFalse, env, vars, depth + 1, mode)
    return c && t && e && t.sort === e.sort ? { smt: `(ite ${c.smt} ${t.smt} ${e.smt})`, sort: t.sort } : undefined
  }
  if (mode === "Real" && ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression) && expr.expression.expression.getText(sf) === "Math") {
    const m = expr.expression.name.text
    if ((m === "max" || m === "min") && expr.arguments.length === 2) {
      const a = lowerExprToSmt(ts, sf, expr.arguments[0]!, env, vars, depth + 1, "Real")
      const b = lowerExprToSmt(ts, sf, expr.arguments[1]!, env, vars, depth + 1, "Real")
      if (!a || !b) return undefined
      return { smt: m === "max" ? `(ite (>= ${a.smt} ${b.smt}) ${a.smt} ${b.smt})` : `(ite (<= ${a.smt} ${b.smt}) ${a.smt} ${b.smt})`, sort: "Real" }
    }
    if (m === "round" && expr.arguments[0]) return lowerExprToSmt(ts, sf, expr.arguments[0], env, vars, depth + 1, "Real")
  }
  return undefined
}

const buildVarDecls = (vars: SmtVars, exprText: string): readonly string[] => [
  ...[...vars.real].map((v) => `(declare-const ${v} Real)`),
  ...[...vars.bool].filter((v) => !vars.real.has(v)).map((v) => `(declare-const ${v} Bool)`),
  ...[...vars.real].map((v) => domainAssertForVar(v, exprText)),
]

const isFloatLiteral = (ts: TsModule, e: TsExpression): boolean => ts.isNumericLiteral(e) && e.text.includes(".") && !Number.isInteger(Number(e.text))

const isMathRoundCall = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean =>
  ts.isCallExpression(n) &&
  ts.isPropertyAccessExpression(n.expression) &&
  n.expression.expression.getText(sf) === "Math" &&
  /^(round|floor|ceil|trunc)$/.test(n.expression.name.text)
const containsRounding = (ts: TsModule, sf: TsSourceFile, node: TsNode): boolean => {
  let ok = false
  const visit = (n: TsNode): void => {
    if (isMathRoundCall(ts, sf, n)) ok = true
    else ts.forEachChild(n, visit)
  }
  visit(node)
  return ok
}
const pctDomain = (v: string, t: string): string => `(assert (and (>= ${v} 0.0) (<= ${v} ${/\/\s*100(?:\.0+)?\b|\(\/\s+[^)]*\s+100(?:\.0+)?\)/.test(t) ? "100.0" : "1.0"})))`
const domainAssertForVar = (v: string, t: string): string =>
  PCT_NAME.test(v)
    ? pctDomain(v, t)
    : `(assert (and (>= ${v} 0.0) (<= ${v} ${/(fixed|coupon|flat)/i.test(v) ? "500.0" : /(subtotal|price|amount|total|balance)/i.test(v) ? "10000.0" : "1000.0"})))`
const extractReturnExpr = (
  ts: TsModule,
  fn: import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression
): TsExpression | undefined => (!fn.body ? undefined : !ts.isBlock(fn.body) ? fn.body : fn.body.statements.find((s) => isRetWithExpr(ts, s))?.expression)

const FRESH_KEY_CALLS = new Set(["crypto.randomUUID", "randomUUID", "uuid", "uuidv4", "nanoid"])
const hasFreshKeyCall = (ts: TsModule, sf: TsSourceFile, node: TsNode): TsNode | undefined => {
  let hit: TsNode | undefined
  const visit = (n: TsNode): void => {
    if (hit !== undefined) return
    if (ts.isCallExpression(n) && FRESH_KEY_CALLS.has(n.expression.getText(sf))) {
      hit = n
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return hit
}

const stripMathMaxZero = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): TsExpression | undefined => {
  if (!ts.isCallExpression(expr) || !ts.isPropertyAccessExpression(expr.expression) || expr.expression.getText(sf) !== "Math.max" || expr.arguments.length !== 2) return undefined
  const [a, b] = [expr.arguments[0]!, expr.arguments[1]!]
  return ts.isNumericLiteral(a) && Number(a.text) === 0 ? b : ts.isNumericLiteral(b) && Number(b.text) === 0 ? a : undefined
}
const extractBindings = (ts: TsModule, scope: TsNode): Map<string, TsExpression> => {
  const env = new Map<string, TsExpression>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) env.set(n.name.text, n.initializer)
    ts.forEachChild(n, visit)
  }
  visit(scope)
  return env
}
const compactModel = (model: string | undefined): string => {
  if (!model) return "witness found"
  const pairs = [...model.matchAll(/\(define-fun\s+([A-Za-z0-9_]+)\s+\(\)\s+(?:Real|Int)\s+([^)]*(?:\([^)]*\)[^)]*)*)\)/g)].map((m) => `${m[1]}=${m[2]!.trim()}`)
  return pairs.slice(0, 6).join(", ") || "witness found"
}

/** Verify pricing conservation, display-vs-payload TOCTOU, float money ops, idempotency key stability, CRDT commutativity, and undo invertibility. */
export const verifyFinancialBmc = async (input: FinancialBmcInput): Promise<FinancialBmcReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "checkout.tsx"
  const sf = input.sourceFile ?? getCachedAst(ts, input.astCache, fileName, input.source)
  const smtShared = {
    z3Path: input.z3Path,
    timeoutMs: input.timeoutMs,
    ...(input.cache !== undefined ? { cache: input.cache } : {}),
    ...(input.signal !== undefined ? { signal: input.signal } : {}),
  }
  const findings: FinancialBmcFinding[] = []
  const receipts: EngineReceipt[] = []
  const env = extractBindings(ts, sf)
  let z3Used = false
  let checkedAny = false

  const displayClamped = new Map<string, { readonly raw: TsExpression; readonly clamped: TsExpression; readonly line: number }>()
  const payloadAmounts: { readonly name: string; readonly expr: TsExpression; readonly line: number }[] = []
  const namedFns = new Map<string, import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression>()

  const hasMoneyContext = MONEY_CONTEXT_RE.test(input.source.replace(/\/\*[\s\S]*?\*\//g, "").replace(/\/\/[^\n]*/g, ""))
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name) namedFns.set(n.name.text, n)
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) {
      if (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer)) namedFns.set(n.name.text, n.initializer)
      const unwrapped = stripMathMaxZero(ts, sf, n.initializer)
      if (unwrapped) displayClamped.set(unwrapped.getText(sf), { raw: unwrapped, clamped: n.initializer, line: lineOf(sf, n) })
      const skipFloatForFile = NON_MONEY_PATH_RE.test(input.fileName ?? "")
      const isMoneyVar = STRONG_MONEY_NAME.test(n.name.text) || (MONEY_NAME.test(n.name.text) && hasMoneyContext)
      if (!skipFloatForFile && isMoneyVar && !NON_MONEY_NAME.test(n.name.text)) {
        const text = n.initializer.getText(sf)
        if (!containsRounding(ts, sf, n.initializer)) {
          let hasFloatOp = false
          const scanFloat = (sub: TsNode): void => {
            if (
              ts.isBinaryExpression(sub) &&
              (sub.operatorToken.kind === ts.SyntaxKind.AsteriskToken || sub.operatorToken.kind === ts.SyntaxKind.PlusToken || sub.operatorToken.kind === ts.SyntaxKind.MinusToken)
            ) {
              if (isFloatLiteral(ts, sub.left) || isFloatLiteral(ts, sub.right)) hasFloatOp = true
            }
            ts.forEachChild(sub, scanFloat)
          }
          scanFloat(n.initializer)
          if (hasFloatOp) {
            checkedAny = true
            findings.push({
              code: "financial-float-arithmetic",
              severity: "warning",
              line: lineOf(sf, n),
              subject: n.name.text,
              message: `Monetary calculation '${n.name.text}' uses raw IEEE-754 float arithmetic (${text}) without integer-cents rounding.`,
              counterexample: `IEEE-754 float expression '${text}' can introduce binary rounding error; compute in integer cents and round explicitly.`,
            })
          }
        }
      }
    }
    if (ts.isJsxExpression(n) && n.expression) {
      const unwrapped = stripMathMaxZero(ts, sf, n.expression)
      if (unwrapped) displayClamped.set(unwrapped.getText(sf), { raw: unwrapped, clamped: n.expression, line: lineOf(sf, n) })
    }
    if (ts.isCallExpression(n) && /\b(fetch|post|put)\b/.test(n.expression.getText(sf))) {
      const argText = n.arguments.map((a) => a.getText(sf)).join(" ")
      if (/(pay|checkout|order|charge|purchase|idempotenc)/i.test(argText)) {
        const noteProp = (sub: TsNode): void => {
          if (ts.isPropertyAssignment(sub) && MONEY_NAME.test(sub.name.getText(sf)))
            payloadAmounts.push({ name: sub.name.getText(sf), expr: sub.initializer, line: lineOf(sf, sub) })
        }
        const noteShort = (sub: TsNode): void => {
          if (ts.isShorthandPropertyAssignment(sub) && MONEY_NAME.test(sub.name.text)) payloadAmounts.push({ name: sub.name.text, expr: sub.name, line: lineOf(sf, sub) })
        }
        const collectPayload = (sub: TsNode): void => {
          noteProp(sub)
          noteShort(sub)
          ts.forEachChild(sub, collectPayload)
        }
        for (const a of n.arguments) collectPayload(a)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)

  // (a) Negative total check
  for (const [name, fn] of namedFns) {
    if (/(total|price|checkout|discount|coupon)/i.test(name)) {
      const ret = extractReturnExpr(ts, fn)
      if (!ret) continue
      const vars = makeSmtVars()
      const lowered = lowerExprToSmt(ts, sf, ret, extractBindings(ts, fn), vars, 0, "Real")
      if (lowered && lowered.sort === "Real" && !hasVarConflict(vars) && vars.real.size + vars.bool.size > 0) {
        const smtExpr = lowered.smt
        const retText = ret.getText(sf)
        const logic = smtExpr.includes("(* ") || smtExpr.includes("(/ ") ? "QF_NRA" : "QF_LRA"
        const smt = [`(set-logic ${logic})`, ...buildVarDecls(vars, `${retText}\n${smtExpr}`), `(assert (< ${smtExpr} 0.0))`, "(check-sat)", "(get-model)"].join("\n")
        const res = await runZ3Smt2(smt, { logic, ruleId: "screenproof/financial/nonneg", ...smtShared })
        if (res.status === "sat" || res.status === "unsat") {
          z3Used = true
          checkedAny = true
        }
        if (res.receipt) receipts.push(res.receipt)
        if (res.status === "sat")
          findings.push({
            code: "financial-negative-total",
            severity: "error",
            line: lineOf(sf, fn),
            subject: name,
            message: `Pricing function '${name}' can produce a negative total under valid discounts.`,
            counterexample: compactModel(res.model),
          })
      }
    }
    if (SUBMIT_NAME.test(name)) {
      const bodyText = fn.body?.getText(sf) ?? ""
      if (/(fetch|post|charge|pay|checkout|idempotenc)/i.test(bodyText) && /(idempotenc|x-idempotency|requestId)/i.test(bodyText)) {
        const keyCall = hasFreshKeyCall(ts, sf, fn.body ?? fn)
        if (keyCall) {
          checkedAny = true
          findings.push({
            code: "checkout-non-stable-idempotency-key",
            severity: "error",
            line: lineOf(sf, keyCall),
            subject: name,
            message: `Fresh idempotency key generated inside submit handler '${name}' causes double-charge on 504 -> Back -> Remount -> Submit or double-click.`,
            counterexample: "submit() #1 -> 504 timeout -> submit() #2 generates new UUID",
          })
        }
      }
    }
    if (/merge/i.test(name) && (await checkCrdtMerge(ts, sf, name, fn, findings, receipts, smtShared))) {
      z3Used = true
      checkedAny = true
    }
  }

  // (b) Display-vs-payload TOCTOU
  for (const p of payloadAmounts) {
    const pText = p.expr.getText(sf)
    const bound = env.get(pText)
    const match = displayClamped.get(pText) ?? (bound ? displayClamped.get(bound.getText(sf)) : undefined)
    if (!match) continue
    const vars = makeSmtVars()
    const dispLower = lowerExprToSmt(ts, sf, match.clamped, env, vars, 0, "Real")
    const payLower = lowerExprToSmt(ts, sf, p.expr, env, vars, 0, "Real")
    if (dispLower && payLower && !hasVarConflict(vars)) {
      const dispSmt = dispLower.smt
      const paySmt = payLower.smt
      const rawTxt = match.raw.getText(sf)
      const logic = dispSmt.includes("(* ") || paySmt.includes("(* ") ? "QF_NRA" : "QF_LRA"
      const smt = [
        `(set-logic ${logic})`,
        ...buildVarDecls(vars, `${rawTxt}\n${dispSmt}\n${paySmt}`),
        `(assert (not (= ${dispSmt} ${paySmt})))`,
        "(check-sat)",
        "(get-model)",
      ].join("\n")
      const res = await runZ3Smt2(smt, { logic, ruleId: "screenproof/financial/toctou", ...smtShared })
      if (res.status !== "unavailable") {
        z3Used = true
        checkedAny = true
      }
      if (res.receipt) receipts.push(res.receipt)
      if (res.status === "sat" || res.status === "unavailable")
        findings.push({
          code: "financial-display-payload-toctou",
          severity: "error",
          line: p.line,
          subject: p.name,
          message: `Display clamps '${rawTxt}' via Math.max(0, ...) at line ${match.line}, while POST payload '${p.name}' sends unclamped '${pText}'.`,
          counterexample: compactModel(res.model),
        })
    }
  }

  // (d) Static Z3 undo(do(s, a)) != s check
  const doFn = namedFns.get("doAction") ?? namedFns.get("apply") ?? namedFns.get("applyDelta")
  const undoFn = namedFns.get("undo") ?? namedFns.get("undoAction")
  if (doFn && undoFn && doFn.parameters.length >= 2 && undoFn.parameters.length >= 1) {
    const doRet = extractReturnExpr(ts, doFn)
    const undoRet = extractReturnExpr(ts, undoFn)
    if (doRet && undoRet && !ts.isObjectLiteralExpression(doRet)) {
      const vars = makeSmtVars()
      const doLower = lowerExprToSmt(ts, sf, doRet, new Map(), vars, 0, "Real")
      const sParam = ts.isIdentifier(doFn.parameters[0]!.name) ? doFn.parameters[0]!.name.text : undefined
      const aParam = ts.isIdentifier(doFn.parameters[1]!.name) ? doFn.parameters[1]!.name.text : undefined
      const uSParam = ts.isIdentifier(undoFn.parameters[0]!.name) ? undoFn.parameters[0]!.name.text : undefined
      const uAParam = undoFn.parameters[1] && ts.isIdentifier(undoFn.parameters[1].name) ? undoFn.parameters[1].name.text : undefined
      const uVars = makeSmtVars()
      const undoLower = lowerExprToSmt(ts, sf, undoRet, new Map(), uVars, 0, "Real")
      if (sParam && aParam && uSParam && doLower && undoLower && !hasVarConflict(vars) && !hasVarConflict(uVars)) {
        let appliedUndo = undoLower.smt.replace(new RegExp(`\\b${escRe(uSParam)}\\b`, "g"), doLower.smt)
        if (uAParam && uAParam !== aParam && uAParam !== uSParam) appliedUndo = appliedUndo.replace(new RegExp(`\\b${escRe(uAParam)}\\b`, "g"), aParam)
        const smt = [
          "(set-logic QF_LRA)",
          `(declare-const ${sParam} Real)`,
          `(declare-const ${aParam} Real)`,
          `(assert (and (>= ${sParam} 0.0) (<= ${sParam} 100.0)))`,
          `(assert (and (>= ${aParam} (- 200.0)) (<= ${aParam} 200.0)))`,
          `(assert (not (= ${appliedUndo} ${sParam})))`,
          "(check-sat)",
          "(get-model)",
        ].join("\n")
        const res = await runZ3Smt2(smt, { logic: "QF_LRA", ruleId: "screenproof/financial/undo", ...smtShared })
        if (res.status === "sat" || res.status === "unsat") {
          z3Used = true
          checkedAny = true
        }
        if (res.receipt) receipts.push(res.receipt)
        if (res.status === "sat") {
          findings.push({
            code: "reducer-lossy-undo",
            severity: "error",
            line: lineOf(sf, doFn),
            subject: "undo(do(s, a))",
            message: `Reducer pair '${doFn.name?.getText(sf) ?? "do"}' / 'undo' is lossy: undo(do(s, a)) != s.`,
            counterexample: compactModel(res.model),
          })
        }
      }
    }
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: z3Used ? "smt-proved" : "static-ir-proved",
    checked: checkedAny || findings.length > 0,
    findings,
    receipts,
    trustBoundary: TRUST_BOUNDARY,
  }
}
