// lemmascript-exempt(io-adapter): Z3 QF_LRA/QF_NRA commutativity verifier for 2-argument CRDT merge functions.
import type { EngineReceipt } from "../../../receipt"
import { lineOf, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { runZ3Smt2 } from "../../smt"
import type { FinancialBmcFinding } from "./financial-bmc"
import { escRe, formatReal } from "./financial-helpers"

type CrdtCtx = { readonly ts: TsModule; readonly sf: TsSourceFile; readonly pA: string; readonly pB: string; readonly field: string | undefined; readonly vars: Set<string> }

const isRetWithExpr = (ts: TsModule, s: import("typescript").Statement): s is import("typescript").ReturnStatement & { readonly expression: TsExpression } =>
  ts.isReturnStatement(s) && s.expression !== undefined

const compactModel = (model: string | undefined): string => {
  if (!model) return "witness found"
  const pairs = [...model.matchAll(/\(define-fun\s+([A-Za-z0-9_]+)\s+\(\)\s+(?:Real|Int)\s+([^)]*(?:\([^)]*\)[^)]*)*)\)/g)].map((m) => `${m[1]}=${m[2]!.trim()}`)
  return pairs.slice(0, 6).join(", ") || "witness found"
}

const crdtSide = (ctx: CrdtCtx, id: string): string | undefined => (id === ctx.pA ? "a" : id === ctx.pB ? "b" : undefined)
const crdtVar = (ctx: CrdtCtx, side: string, field: string | undefined): string => {
  const v = field !== undefined ? `${side}_${field}` : side
  ctx.vars.add(v)
  return v
}
const crdtIdentLeaf = (ctx: CrdtCtx, e: import("typescript").Identifier): string | undefined => {
  const s = crdtSide(ctx, e.text)
  return s ? crdtVar(ctx, s, ctx.field) : undefined
}
const crdtPropLeaf = (ctx: CrdtCtx, e: import("typescript").PropertyAccessExpression): string | undefined => {
  const s = ctx.ts.isIdentifier(e.expression) ? crdtSide(ctx, e.expression.text) : undefined
  return s ? crdtVar(ctx, s, e.name.text) : undefined
}
const crdtRealLeaf = (ctx: CrdtCtx, e: TsExpression): string | undefined => {
  if (ctx.ts.isNumericLiteral(e)) return formatReal(Number(e.text))
  return ctx.ts.isIdentifier(e) ? crdtIdentLeaf(ctx, e) : ctx.ts.isPropertyAccessExpression(e) ? crdtPropLeaf(ctx, e) : undefined
}
const crdtLeaf = (ctx: CrdtCtx, e: TsExpression, mode: "Real" | "Bool"): string | undefined =>
  mode === "Bool" ? (e.kind === ctx.ts.SyntaxKind.TrueKeyword ? "true" : e.kind === ctx.ts.SyntaxKind.FalseKeyword ? "false" : undefined) : crdtRealLeaf(ctx, e)

const crdtCmpOp = (ts: TsModule, k: import("typescript").SyntaxKind): string | undefined => {
  const tbl: Partial<Record<import("typescript").SyntaxKind, string>> = {
    [ts.SyntaxKind.GreaterThanToken]: ">",
    [ts.SyntaxKind.GreaterThanEqualsToken]: ">=",
    [ts.SyntaxKind.LessThanToken]: "<",
    [ts.SyntaxKind.LessThanEqualsToken]: "<=",
    [ts.SyntaxKind.EqualsEqualsEqualsToken]: "=",
    [ts.SyntaxKind.EqualsEqualsToken]: "=",
    [ts.SyntaxKind.ExclamationEqualsEqualsToken]: "distinct",
    [ts.SyntaxKind.ExclamationEqualsToken]: "distinct",
  }
  return tbl[k]
}
const crdtArithOp = (ts: TsModule, k: import("typescript").SyntaxKind): string | undefined => {
  const tbl: Partial<Record<import("typescript").SyntaxKind, string>> = { [ts.SyntaxKind.PlusToken]: "+", [ts.SyntaxKind.MinusToken]: "-", [ts.SyntaxKind.AsteriskToken]: "*" }
  return tbl[k]
}
const crdtLogicOp = (ts: TsModule, k: import("typescript").SyntaxKind): string | undefined =>
  k === ts.SyntaxKind.AmpersandAmpersandToken ? "and" : k === ts.SyntaxKind.BarBarToken ? "or" : undefined
const crdtBin = (ctx: CrdtCtx, e: import("typescript").BinaryExpression, op: string, inMode: "Real" | "Bool"): string | undefined => {
  const [l, r] = [lowerCrdtExpr(ctx, e.left, inMode), lowerCrdtExpr(ctx, e.right, inMode)]
  return l && r ? `(${op} ${l} ${r})` : undefined
}
const crdtBoolBin = (ctx: CrdtCtx, e: import("typescript").BinaryExpression): string | undefined => {
  const logic = crdtLogicOp(ctx.ts, e.operatorToken.kind)
  if (logic) return crdtBin(ctx, e, logic, "Bool")
  const c = crdtCmpOp(ctx.ts, e.operatorToken.kind)
  return c ? crdtBin(ctx, e, c, "Real") : undefined
}
const crdtBinary = (ctx: CrdtCtx, e: import("typescript").BinaryExpression, mode: "Real" | "Bool"): string | undefined => {
  if (mode === "Bool") return crdtBoolBin(ctx, e)
  const a = crdtArithOp(ctx.ts, e.operatorToken.kind)
  return a ? crdtBin(ctx, e, a, "Real") : undefined
}
const isMathCall2 = (ctx: CrdtCtx, e: import("typescript").CallExpression): boolean =>
  ctx.ts.isPropertyAccessExpression(e.expression) && e.expression.expression.getText(ctx.sf) === "Math" && e.arguments.length === 2
const mathMinMaxOp = (ctx: CrdtCtx, e: import("typescript").CallExpression): string | undefined => {
  const name = isMathCall2(ctx, e) ? (e.expression as import("typescript").PropertyAccessExpression).name.text : ""
  return name === "max" ? ">=" : name === "min" ? "<=" : undefined
}
const crdtMathCall = (ctx: CrdtCtx, e: import("typescript").CallExpression): string | undefined => {
  const op = mathMinMaxOp(ctx, e)
  if (!op) return undefined
  const [l, r] = [lowerCrdtExpr(ctx, e.arguments[0]!, "Real"), lowerCrdtExpr(ctx, e.arguments[1]!, "Real")]
  return l && r ? `(ite (${op} ${l} ${r}) ${l} ${r})` : undefined
}
const lowerCrdtCond = (ctx: CrdtCtx, e: import("typescript").ConditionalExpression, mode: "Real" | "Bool"): string | undefined => {
  const [c, t, f] = [lowerCrdtExpr(ctx, e.condition, "Bool"), lowerCrdtExpr(ctx, e.whenTrue, mode), lowerCrdtExpr(ctx, e.whenFalse, mode)]
  return c && t && f ? `(ite ${c} ${t} ${f})` : undefined
}
const lowerCrdtRealOrBin = (ctx: CrdtCtx, e: TsExpression, mode: "Real" | "Bool"): string | undefined =>
  mode === "Real" && ctx.ts.isCallExpression(e) ? crdtMathCall(ctx, e) : ctx.ts.isBinaryExpression(e) ? crdtBinary(ctx, e, mode) : undefined
const lowerCrdtCompound = (ctx: CrdtCtx, e: TsExpression, mode: "Real" | "Bool"): string | undefined =>
  ctx.ts.isConditionalExpression(e) ? lowerCrdtCond(ctx, e, mode) : lowerCrdtRealOrBin(ctx, e, mode)
const unwrapExprNode = (ts: TsModule, e: TsExpression): TsExpression =>
  ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) ? unwrapExprNode(ts, e.expression) : e
const lowerCrdtExpr = (ctx: CrdtCtx, raw: TsExpression, mode: "Real" | "Bool"): string | undefined => {
  const e = unwrapExprNode(ctx.ts, raw),
    leaf = crdtLeaf(ctx, e, mode)
  return leaf !== undefined ? leaf : lowerCrdtCompound(ctx, e, mode)
}
const isCrdtIfRet = (ts: TsModule, s: import("typescript").Statement): s is import("typescript").IfStatement & { readonly thenStatement: import("typescript").ReturnStatement } =>
  ts.isIfStatement(s) && !s.elseStatement && ts.isReturnStatement(s.thenStatement) && s.thenStatement.expression !== undefined
const lowerCrdtIfChain = (
  ctx: CrdtCtx,
  s: import("typescript").IfStatement & { readonly thenStatement: import("typescript").ReturnStatement },
  f: string | undefined
): string | undefined => {
  const [c, t] = [lowerCrdtExpr(ctx, s.expression, "Bool"), lowerCrdtExpr(ctx, s.thenStatement.expression!, "Real")]
  return c && t && f ? `(ite ${c} ${t} ${f})` : undefined
}
const lowerCrdtStmts = (ctx: CrdtCtx, stmts: readonly import("typescript").Statement[], i: number): string | undefined => {
  const s = stmts[i]
  if (!s) return undefined
  if (isRetWithExpr(ctx.ts, s)) return lowerCrdtExpr(ctx, s.expression, "Real")
  return isCrdtIfRet(ctx.ts, s) ? lowerCrdtIfChain(ctx, s, lowerCrdtStmts(ctx, stmts, i + 1)) : undefined
}
const lowerCrdtBody = (ctx: CrdtCtx, body: TsNode): string | undefined =>
  ctx.ts.isBlock(body) ? lowerCrdtStmts(ctx, body.statements, 0) : lowerCrdtExpr(ctx, body as TsExpression, "Real")
const crdtCheckEqs = (ts: TsModule, sf: TsSourceFile, body: TsNode, pA: string, pB: string, targets: readonly (string | undefined)[], vars: Set<string>): string[] => {
  const eqs: string[] = []
  for (const field of targets) {
    const ab = lowerCrdtBody({ ts, sf, pA, pB, field, vars }, body),
      ba = lowerCrdtBody({ ts, sf, pA: pB, pB: pA, field, vars }, body)
    if (!ab || !ba) return []
    eqs.push(`(= ${ab} ${ba})`)
  }
  return eqs
}

/** Verify commutativity (`merge(a, b) == merge(b, a)`) for a 2-argument CRDT merge function via Z3. */
export const checkCrdtMerge = async (
  ts: TsModule,
  sf: TsSourceFile,
  name: string,
  fn: import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression,
  findings: FinancialBmcFinding[],
  receipts: EngineReceipt[],
  smtShared: Parameters<typeof runZ3Smt2>[1]
): Promise<boolean> => {
  if (fn.parameters.length !== 2 || !ts.isIdentifier(fn.parameters[0]!.name) || !ts.isIdentifier(fn.parameters[1]!.name) || !fn.body) return false
  const [pA, pB, bodyText] = [fn.parameters[0]!.name.text, fn.parameters[1]!.name.text, fn.body.getText(sf)]
  const fields = [...new Set([...bodyText.matchAll(new RegExp(`\\b(?:${escRe(pA)}|${escRe(pB)})\\.([A-Za-z_][A-Za-z0-9_]*)`, "g"))].map((m) => m[1]!))]
  const usesObj = fields.length > 0 && new RegExp(`\\breturn\\s+(?:[^;]*\\?\\s*)?(?:${escRe(pA)}|${escRe(pB)})\\b(?![.\\[])`).test(bodyText)
  const vars = new Set<string>(),
    eqs = crdtCheckEqs(ts, sf, fn.body, pA, pB, usesObj ? [...new Set([...fields, "val"])] : [undefined], vars)
  if (eqs.length > 0 && vars.size > 0) {
    const logic = eqs.some((q) => q.includes("(* ")) ? "QF_NRA" : "QF_LRA"
    const allVars = [...new Set([...vars, ...[...vars].map((v) => (v.startsWith("a") ? `b${v.slice(1)}` : `a${v.slice(1)}`))])]
    const extra = allVars.includes("a_id") && allVars.includes("b_id") ? [`(assert (not (= a_id b_id)))`] : []
    const smt = [`(set-logic ${logic})`, ...allVars.map((v) => `(declare-const ${v} Real)`), ...extra, `(assert (not (and ${eqs.join(" ")})))`, "(check-sat)", "(get-model)"].join(
      "\n"
    )
    const res = await runZ3Smt2(smt, { ...smtShared, logic, ruleId: "screenproof/financial/crdt-merge" })
    if (res.receipt) receipts.push(res.receipt)
    if (res.status === "sat")
      findings.push({
        code: "crdt-merge-non-commutative",
        severity: "error",
        line: lineOf(sf, fn),
        subject: name,
        message: `CRDT merge function '${name}' is not commutative: Z3 found (a, b) where merge(a, b) != merge(b, a).`,
        counterexample: compactModel(res.model),
      })
    return res.status === "sat" || res.status === "unsat"
  }
  const hasTie = new RegExp(
    `(?:${escRe(pA)}\\.(?:id|nodeId|clientId|peerId|actor|site|val|value)\\s*[<>]=?|${escRe(pB)}\\.(?:id|nodeId|clientId|peerId|actor|site|val|value)\\s*[<>]=?|Math\\.max\\()`
  ).test(bodyText)
  if (/(ts|timestamp|clock|updatedAt)/i.test(bodyText) && !hasTie)
    findings.push({
      code: "crdt-merge-non-commutative",
      severity: "error",
      line: lineOf(sf, fn),
      subject: name,
      message: `CRDT merge function '${name}' is not commutative when timestamps tie (missing deterministic node/id tie-breaker).`,
      counterexample: "a.ts === b.ts with a.val !== b.val -> merge(a, b) !== merge(b, a)",
    })
  return false
}
