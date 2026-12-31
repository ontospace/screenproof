// lemmascript-exempt(io-adapter): Financial conservation, display-vs-payload TOCTOU, idempotency key stability, and CRDT/undo Z3 verifier.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

export interface FinancialBmcInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly z3Path?: string
  readonly timeoutMs?: number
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
  readonly findings: readonly FinancialBmcFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Server-side pricing and payment processor guarantees",
    reason: "Client-side arithmetic, idempotency key reuse, and algebraic reducer checks run in Z3 QF_LRA/QF_LIA over extracted AST expressions.",
    mitigation: "Recompute authoritative totals server-side in integer cents and enforce database idempotency constraints.",
  },
]

const MONEY_NAME = /(total|subtotal|price|amount|discount|coupon|charge|fee|tax|balance|cost|cents)/i
const PCT_NAME = /(pct|percent|rate|ratio|discountPct|percentOff)/i
const SUBMIT_NAME = /(submit|checkout|pay|charge|purchase|placeOrder|onSubmit|handleSubmit)/i

const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const formatReal = (n: number): string =>
  n < 0 ? `(- ${Math.abs(n).toString().includes(".") ? Math.abs(n) : `${Math.abs(n)}.0`})` : n.toString().includes(".") ? `${n}` : `${n}.0`

const lowerExprToSmt = (ts: TsModule, sf: TsSourceFile, expr: TsExpression, env: ReadonlyMap<string, TsExpression>, vars: Set<string>, depth = 0): string | undefined => {
  if (depth > 8) return undefined
  if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
    return lowerExprToSmt(ts, sf, expr.expression, env, vars, depth + 1)
  }
  if (ts.isNumericLiteral(expr)) return formatReal(Number(expr.text))
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.MinusToken) {
    const inner = lowerExprToSmt(ts, sf, expr.operand, env, vars, depth + 1)
    return inner ? `(- ${inner})` : undefined
  }
  if (ts.isIdentifier(expr)) {
    const bound = env.get(expr.text)
    if (bound) return lowerExprToSmt(ts, sf, bound, env, vars, depth + 1)
    vars.add(expr.text)
    return expr.text
  }
  if (ts.isPropertyAccessExpression(expr)) {
    const name = expr.getText(sf).replaceAll(".", "_")
    if (/^[A-Za-z_][A-Za-z0-9_]*$/.test(name)) {
      vars.add(name)
      return name
    }
    return undefined
  }
  if (ts.isBinaryExpression(expr)) {
    const l = lowerExprToSmt(ts, sf, expr.left, env, vars, depth + 1)
    const r = lowerExprToSmt(ts, sf, expr.right, env, vars, depth + 1)
    if (!l || !r) return undefined
    const k = expr.operatorToken.kind
    if (k === ts.SyntaxKind.PlusToken) return `(+ ${l} ${r})`
    if (k === ts.SyntaxKind.MinusToken) return `(- ${l} ${r})`
    if (k === ts.SyntaxKind.AsteriskToken) return `(* ${l} ${r})`
    if (k === ts.SyntaxKind.SlashToken) return `(/ ${l} ${r})`
    if (k === ts.SyntaxKind.GreaterThanToken) return `(> ${l} ${r})`
    if (k === ts.SyntaxKind.GreaterThanEqualsToken) return `(>= ${l} ${r})`
    if (k === ts.SyntaxKind.LessThanToken) return `(< ${l} ${r})`
    if (k === ts.SyntaxKind.LessThanEqualsToken) return `(<= ${l} ${r})`
    if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return `(= ${l} ${r})`
    if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) return `(not (= ${l} ${r}))`
    return undefined
  }
  if (ts.isConditionalExpression(expr)) {
    const c = lowerExprToSmt(ts, sf, expr.condition, env, vars, depth + 1)
    const t = lowerExprToSmt(ts, sf, expr.whenTrue, env, vars, depth + 1)
    const e = lowerExprToSmt(ts, sf, expr.whenFalse, env, vars, depth + 1)
    return c && t && e ? `(ite ${c} ${t} ${e})` : undefined
  }
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression) && expr.expression.expression.getText(sf) === "Math") {
    const m = expr.expression.name.text
    if ((m === "max" || m === "min") && expr.arguments.length === 2) {
      const a = lowerExprToSmt(ts, sf, expr.arguments[0]!, env, vars, depth + 1)
      const b = lowerExprToSmt(ts, sf, expr.arguments[1]!, env, vars, depth + 1)
      if (!a || !b) return undefined
      return m === "max" ? `(ite (>= ${a} ${b}) ${a} ${b})` : `(ite (<= ${a} ${b}) ${a} ${b})`
    }
    if (m === "round" && expr.arguments[0]) return lowerExprToSmt(ts, sf, expr.arguments[0], env, vars, depth + 1)
  }
  return undefined
}

const isFloatLiteral = (ts: TsModule, e: TsExpression): boolean => ts.isNumericLiteral(e) && e.text.includes(".") && !Number.isInteger(Number(e.text))

const containsRounding = (ts: TsModule, sf: TsSourceFile, node: TsNode): boolean => {
  let ok = false
  const visit = (n: TsNode): void => {
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      n.expression.expression.getText(sf) === "Math" &&
      /^(round|floor|ceil|trunc)$/.test(n.expression.name.text)
    ) {
      ok = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return ok
}

const stripMathMaxZero = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): TsExpression | undefined => {
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression) && expr.expression.getText(sf) === "Math.max" && expr.arguments.length === 2) {
    const a = expr.arguments[0]!
    const b = expr.arguments[1]!
    if (ts.isNumericLiteral(a) && Number(a.text) === 0) return b
    if (ts.isNumericLiteral(b) && Number(b.text) === 0) return a
  }
  return undefined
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
  const pairs: string[] = []
  for (const m of model.matchAll(/\(define-fun\s+([A-Za-z0-9_]+)\s+\(\)\s+(?:Real|Int)\s+([^)]*(?:\([^)]*\)[^)]*)*)\)/g)) {
    pairs.push(`${m[1]}=${m[2]!.trim()}`)
  }
  return pairs.slice(0, 6).join(", ") || "witness found"
}

const domainAssertForVar = (v: string, exprText: string): string => {
  if (PCT_NAME.test(v)) {
    return exprText.includes("/ 100") ? `(assert (and (>= ${v} 0.0) (<= ${v} 100.0)))` : `(assert (and (>= ${v} 0.0) (<= ${v} 1.0)))`
  }
  if (/(fixed|coupon|flat)/i.test(v)) return `(assert (and (>= ${v} 0.0) (<= ${v} 500.0)))`
  if (/(subtotal|price|amount|total|balance)/i.test(v)) return `(assert (and (>= ${v} 0.0) (<= ${v} 10000.0)))`
  return `(assert (and (>= ${v} 0.0) (<= ${v} 1000.0)))`
}

const extractReturnExpr = (
  ts: TsModule,
  fn: import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression
): TsExpression | undefined => {
  if (!fn.body) return undefined
  if (!ts.isBlock(fn.body)) return fn.body
  const ret = fn.body.statements.find((s) => ts.isReturnStatement(s) && s.expression !== undefined)
  return ret && ts.isReturnStatement(ret) ? ret.expression : undefined
}

const hasFreshKeyCall = (ts: TsModule, sf: TsSourceFile, node: TsNode): TsNode | undefined => {
  let hit: TsNode | undefined
  const visit = (n: TsNode): void => {
    if (hit) return
    if (ts.isCallExpression(n)) {
      const txt = n.expression.getText(sf)
      if (txt === "crypto.randomUUID" || txt === "randomUUID" || txt === "uuid" || txt === "uuidv4" || txt === "nanoid") {
        hit = n
        return
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return hit
}

const checkCrdtMerge = async (
  ts: TsModule,
  sf: TsSourceFile,
  name: string,
  fn: import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression,
  input: FinancialBmcInput,
  findings: FinancialBmcFinding[],
  receipts: EngineReceipt[]
): Promise<boolean> => {
  if (fn.parameters.length !== 2) return false
  const pA = fn.parameters[0]!.name.getText(sf)
  const pB = fn.parameters[1]!.name.getText(sf)
  const bodyText = fn.body?.getText(sf) ?? ""
  if (!/(ts|timestamp|clock|updatedAt)/i.test(bodyText)) return false
  const hasTieBreak = new RegExp(
    `(?:${pA}\\.(?:id|nodeId|clientId|peerId|actor|site|val|value)\\s*[<>]=?|${pB}\\.(?:id|nodeId|clientId|peerId|actor|site|val|value)\\s*[<>]=?|Math\\.max\\()`
  ).test(bodyText)
  if (hasTieBreak) return false
  const smt = [
    "(set-logic QF_LIA)",
    "(declare-const a_ts Int) (declare-const b_ts Int)",
    "(declare-const a_v Int) (declare-const b_v Int)",
    `(define-fun merge ((t1 Int) (v1 Int) (t2 Int) (v2 Int)) Int (ite (> t1 t2) v1 ${bodyText.includes(">=") ? "(ite (= t1 t2) v1 v2)" : "v2"}))`,
    "(assert (not (= (merge a_ts a_v b_ts b_v) (merge b_ts b_v a_ts a_v))))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  const res = await runZ3Smt2(smt, { logic: "QF_LIA", ruleId: "screenproof/financial/crdt", z3Path: input.z3Path, timeoutMs: input.timeoutMs })
  if (res.receipt) receipts.push(res.receipt)
  if (res.status === "sat" || res.status === "unavailable") {
    findings.push({
      code: "crdt-merge-non-commutative",
      severity: "error",
      line: lineOf(sf, fn),
      subject: name,
      message: `CRDT merge function '${name}' is not commutative when timestamps tie (missing deterministic node/id tie-breaker).`,
      counterexample: compactModel(res.model),
    })
  }
  return res.status !== "unavailable"
}

/** Verify pricing conservation, display-vs-payload TOCTOU, float money ops, idempotency key stability, CRDT commutativity, and undo invertibility. */
export const verifyFinancialBmc = async (input: FinancialBmcInput): Promise<FinancialBmcReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "checkout.tsx"
  const sf = input.sourceFile ?? ts.createSourceFile(fileName, input.source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".ts") ? ts.ScriptKind.TS : ts.ScriptKind.TSX)
  const findings: FinancialBmcFinding[] = []
  const receipts: EngineReceipt[] = []
  const env = extractBindings(ts, sf)
  let z3Used = false

  const displayClamped = new Map<string, { readonly raw: TsExpression; readonly clamped: TsExpression; readonly line: number }>()
  const payloadAmounts: { readonly name: string; readonly expr: TsExpression; readonly line: number }[] = []
  const namedFns = new Map<string, import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression>()

  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name) namedFns.set(n.name.text, n)
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) {
      if (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer)) namedFns.set(n.name.text, n.initializer)
      const unwrapped = stripMathMaxZero(ts, sf, n.initializer)
      if (unwrapped) displayClamped.set(unwrapped.getText(sf), { raw: unwrapped, clamped: n.initializer, line: lineOf(sf, n) })
      if (MONEY_NAME.test(n.name.text)) {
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
            findings.push({
              code: "financial-float-arithmetic",
              severity: "warning",
              line: lineOf(sf, n),
              subject: n.name.text,
              message: `Monetary calculation '${n.name.text}' uses raw IEEE-754 float arithmetic (${text}) without integer-cents rounding.`,
              counterexample: "0.1 + 0.2 === 0.30000000000000004",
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
        const collectPayload = (sub: TsNode): void => {
          if (ts.isPropertyAssignment(sub) && MONEY_NAME.test(sub.name.getText(sf)))
            payloadAmounts.push({ name: sub.name.getText(sf), expr: sub.initializer, line: lineOf(sf, sub) })
          if (ts.isShorthandPropertyAssignment(sub) && MONEY_NAME.test(sub.name.text)) payloadAmounts.push({ name: sub.name.text, expr: sub.name, line: lineOf(sf, sub) })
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
      const vars = new Set<string>()
      const smtExpr = lowerExprToSmt(ts, sf, ret, extractBindings(ts, fn), vars)
      if (smtExpr && vars.size > 0) {
        const retText = ret.getText(sf)
        const logic = smtExpr.includes("(* ") || smtExpr.includes("(/ ") ? "QF_NRA" : "QF_LRA"
        const smt = [
          `(set-logic ${logic})`,
          ...[...vars].map((v) => `(declare-const ${v} Real)`),
          ...[...vars].map((v) => domainAssertForVar(v, retText)),
          `(assert (< ${smtExpr} 0.0))`,
          "(check-sat)",
          "(get-model)",
        ].join("\n")
        const res = await runZ3Smt2(smt, { logic, ruleId: "screenproof/financial/nonneg", z3Path: input.z3Path, timeoutMs: input.timeoutMs })
        if (res.status !== "unavailable") z3Used = true
        if (res.receipt) receipts.push(res.receipt)
        if (res.status === "sat") {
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
    }
    // Idempotency key generated inside submit/checkout handler
    if (SUBMIT_NAME.test(name)) {
      const bodyText = fn.body?.getText(sf) ?? ""
      if (/(fetch|post|charge|pay|checkout|idempotenc)/i.test(bodyText)) {
        const keyCall = hasFreshKeyCall(ts, sf, fn.body ?? fn)
        if (keyCall && /(idempotenc|x-idempotency|requestId)/i.test(bodyText)) {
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
    if (/merge/i.test(name)) {
      if (await checkCrdtMerge(ts, sf, name, fn, input, findings, receipts)) z3Used = true
    }
  }

  // (b) Display-vs-payload TOCTOU
  for (const p of payloadAmounts) {
    const pText = p.expr.getText(sf)
    const bound = env.get(pText)
    const match = displayClamped.get(pText) ?? (bound ? displayClamped.get(bound.getText(sf)) : undefined)
    if (!match) continue
    const vars = new Set<string>()
    const dispSmt = lowerExprToSmt(ts, sf, match.clamped, env, vars)
    const paySmt = lowerExprToSmt(ts, sf, p.expr, env, vars)
    if (dispSmt && paySmt) {
      const rawTxt = match.raw.getText(sf)
      const logic = dispSmt.includes("(* ") || paySmt.includes("(* ") ? "QF_NRA" : "QF_LRA"
      const smt = [
        `(set-logic ${logic})`,
        ...[...vars].map((v) => `(declare-const ${v} Real)`),
        ...[...vars].map((v) => domainAssertForVar(v, rawTxt)),
        `(assert (not (= ${dispSmt} ${paySmt})))`,
        "(check-sat)",
        "(get-model)",
      ].join("\n")
      const res = await runZ3Smt2(smt, { logic, ruleId: "screenproof/financial/toctou", z3Path: input.z3Path, timeoutMs: input.timeoutMs })
      if (res.status !== "unavailable") z3Used = true
      if (res.receipt) receipts.push(res.receipt)
      if (res.status === "sat" || res.status === "unavailable") {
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
  }

  // (d) Static Z3 undo(do(s, a)) != s check
  const doFn = namedFns.get("doAction") ?? namedFns.get("apply") ?? namedFns.get("applyDelta")
  const undoFn = namedFns.get("undo") ?? namedFns.get("undoAction")
  if (doFn && undoFn && doFn.parameters.length >= 2 && undoFn.parameters.length >= 1) {
    const doRet = extractReturnExpr(ts, doFn)
    const undoRet = extractReturnExpr(ts, undoFn)
    if (doRet && undoRet && !ts.isObjectLiteralExpression(doRet)) {
      const vars = new Set<string>()
      const doSmt = lowerExprToSmt(ts, sf, doRet, new Map(), vars)
      const sParam = doFn.parameters[0]!.name.getText(sf)
      const aParam = doFn.parameters[1]!.name.getText(sf)
      const uSParam = undoFn.parameters[0]!.name.getText(sf)
      const uVars = new Set<string>()
      const undoSmt = lowerExprToSmt(ts, sf, undoRet, new Map(), uVars)
      if (doSmt && undoSmt) {
        const appliedUndo = undoSmt.replace(new RegExp(`\\b${uSParam}\\b`, "g"), doSmt)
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
        const res = await runZ3Smt2(smt, { logic: "QF_LRA", ruleId: "screenproof/financial/undo", z3Path: input.z3Path, timeoutMs: input.timeoutMs })
        if (res.status !== "unavailable") z3Used = true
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

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: z3Used ? "smt-proved" : "static-ir-proved", findings, receipts, trustBoundary: TRUST_BOUNDARY }
}
