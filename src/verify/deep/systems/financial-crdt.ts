// Z3 QF_LRA/QF_NRA commutativity verifier for 2-argument CRDT merge functions.
import type { EngineReceipt } from "../../../receipt"
import { lineOf, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { runZ3Smt2 } from "../../smt"
import type { FinancialBmcFinding } from "./financial-bmc"
import { escRe, formatReal, isRetWithExpr } from "./financial-helpers"

type CrdtCtx = { readonly ts: TsModule; readonly sf: TsSourceFile; readonly pA: string; readonly pB: string; readonly field: string | undefined; readonly vars: Set<string> }

const formatSmtValue = (raw: string): string => {
  const s = raw.trim()
  const negDiv = /^\(-\s+\(\/\s+([\d.]+)\s+([\d.]+)\)\)$/.exec(s)
  if (negDiv) {
    const v = -(Number(negDiv[1]) / Number(negDiv[2]))
    return Number.isFinite(v) ? String(Math.round(v * 1e6) / 1e6) : `-${negDiv[1]}/${negDiv[2]}`
  }
  const div = /^\(\/\s+([\d.]+)\s+([\d.]+)\)$/.exec(s)
  if (div) {
    const v = Number(div[1]) / Number(div[2])
    return Number.isFinite(v) ? String(Math.round(v * 1e6) / 1e6) : `${div[1]}/${div[2]}`
  }
  const neg = /^\(-\s+([\d.]+)\)$/.exec(s)
  if (neg) return `-${neg[1]}`
  return s
}

const readBalancedExpr = (text: string, start: number): { readonly expr: string; readonly end: number } | undefined => {
  let i = start
  while (i < text.length && /\s/.test(text[i]!)) i += 1
  if (i >= text.length) return undefined
  if (text[i] !== "(") {
    let j = i
    while (j < text.length && !/[\s)]/.test(text[j]!)) j += 1
    return { expr: text.slice(i, j), end: j }
  }
  let depth = 0
  let j = i
  while (j < text.length) {
    if (text[j] === "(") depth += 1
    else if (text[j] === ")") {
      depth -= 1
      if (depth === 0) return { expr: text.slice(i, j + 1), end: j + 1 }
    }
    j += 1
  }
  return undefined
}

const compactModel = (model: string | undefined): string => {
  if (!model) return "witness found"
  const pairs: string[] = []
  const re = /\(define-fun\s+([A-Za-z0-9_]+)\s+\(\)\s+(?:Real|Int|String|Bool)\s+/g
  let m: RegExpExecArray | null
  while ((m = re.exec(model)) !== null && pairs.length < 6) {
    const val = readBalancedExpr(model, m.index + m[0].length)
    if (val) pairs.push(`${m[1]}=${formatSmtValue(val.expr)}`)
  }
  return pairs.join(", ") || "witness found"
}

type SmtSort = "Real" | "Int" | "String" | "Bool"

const sortFromTypeNode = (ts: TsModule, typeNode: import("typescript").TypeNode | undefined): SmtSort | undefined => {
  if (typeNode === undefined) return undefined
  if (typeNode.kind === ts.SyntaxKind.StringKeyword) return "String"
  if (typeNode.kind === ts.SyntaxKind.BooleanKeyword) return "Bool"
  if (typeNode.kind === ts.SyntaxKind.NumberKeyword) return "Real"
  return undefined
}

const collectMembersSorts = (ts: TsModule, members: readonly import("typescript").TypeElement[], out: Map<string, SmtSort>): void => {
  for (const m of members) {
    if (!ts.isPropertySignature(m) || !ts.isIdentifier(m.name)) continue
    const s = sortFromTypeNode(ts, m.type)
    if (s !== undefined) out.set(m.name.text, s)
  }
}

const resolveParamFieldSorts = (ts: TsModule, sf: TsSourceFile, param: import("typescript").ParameterDeclaration): ReadonlyMap<string, SmtSort> => {
  const out = new Map<string, SmtSort>()
  const t = param.type
  if (t === undefined) return out
  if (ts.isTypeLiteralNode(t)) {
    collectMembersSorts(ts, t.members, out)
    return out
  }
  if (!ts.isTypeReferenceNode(t) || !ts.isIdentifier(t.typeName)) return out
  const targetName = t.typeName.text
  const visit = (n: TsNode): void => {
    if (ts.isInterfaceDeclaration(n) && n.name.text === targetName) collectMembersSorts(ts, n.members, out)
    else if (ts.isTypeAliasDeclaration(n) && n.name.text === targetName && ts.isTypeLiteralNode(n.type)) collectMembersSorts(ts, n.type.members, out)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

const sortForReplicaVar = (varName: string, fieldSorts: ReadonlyMap<string, SmtSort>): SmtSort => {
  const sep = varName.indexOf("_")
  const field = sep >= 0 ? varName.slice(sep + 1) : varName
  return fieldSorts.get(field) ?? "Real"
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
const crdtCheckEqs = (
  ts: TsModule,
  sf: TsSourceFile,
  body: TsNode,
  pA: string,
  pB: string,
  targets: readonly (string | undefined)[],
  vars: Set<string>,
  fieldSorts: ReadonlyMap<string, SmtSort>
): string[] => {
  const eqs: string[] = []
  for (const field of targets) {
    const sort = field !== undefined ? (fieldSorts.get(field) ?? "Real") : "Real"
    if (sort === "String" || sort === "Bool") {
      // Lower returning the winning replica object's string/bool field using its exact sort.
      const ab = lowerCrdtObjField(ts, sf, body, pA, pB, field!, vars)
      const ba = lowerCrdtObjField(ts, sf, body, pB, pA, field!, vars)
      if (!ab || !ba) return []
      eqs.push(`(= ${ab} ${ba})`)
      continue
    }
    const ab = lowerCrdtBody({ ts, sf, pA, pB, field, vars }, body),
      ba = lowerCrdtBody({ ts, sf, pA: pB, pB: pA, field, vars }, body)
    if (!ab || !ba) return []
    eqs.push(`(= ${ab} ${ba})`)
  }
  return eqs
}

const lowerCrdtObjField = (ts: TsModule, sf: TsSourceFile, body: TsNode, pA: string, pB: string, field: string, vars: Set<string>): string | undefined => {
  const retExpr =
    ts.isBlock(body) && body.statements.length === 1 && isRetWithExpr(ts, body.statements[0]!)
      ? body.statements[0]!.expression
      : !ts.isBlock(body)
        ? (body as TsExpression)
        : undefined
  if (retExpr === undefined || !ts.isConditionalExpression(unwrapExprNode(ts, retExpr))) return undefined
  const cond = unwrapExprNode(ts, retExpr) as import("typescript").ConditionalExpression
  const ctx: CrdtCtx = { ts, sf, pA, pB, field, vars }
  const c = lowerCrdtExpr(ctx, cond.condition, "Bool")
  const wt = unwrapExprNode(ts, cond.whenTrue)
  const wf = unwrapExprNode(ts, cond.whenFalse)
  const t = ts.isIdentifier(wt) && crdtSide(ctx, wt.text) !== undefined ? crdtVar(ctx, crdtSide(ctx, wt.text)!, field) : undefined
  const f = ts.isIdentifier(wf) && crdtSide(ctx, wf.text) !== undefined ? crdtVar(ctx, crdtSide(ctx, wf.text)!, field) : undefined
  return c && t && f ? `(ite ${c} ${t} ${f})` : undefined
}

const CRDT_TS_FIELD_RE = /^(?:ts|timestamp|updatedAt|clock|lamport|version|rev|seq|hlc)$/i

const findCrdtTsComparison = (ts: TsModule, body: TsNode, pA: string, pB: string): string | undefined => {
  const getSideTsField = (e: TsExpression): { side: string; field: string } | undefined => {
    const u = unwrapExprNode(ts, e)
    if (!ts.isPropertyAccessExpression(u) || !ts.isIdentifier(u.expression)) return undefined
    if (u.expression.text !== pA && u.expression.text !== pB) return undefined
    return CRDT_TS_FIELD_RE.test(u.name.text) ? { side: u.expression.text, field: u.name.text } : undefined
  }
  const cmpOps = new Set([
    ts.SyntaxKind.GreaterThanToken,
    ts.SyntaxKind.GreaterThanEqualsToken,
    ts.SyntaxKind.LessThanToken,
    ts.SyntaxKind.LessThanEqualsToken,
    ts.SyntaxKind.EqualsEqualsEqualsToken,
    ts.SyntaxKind.EqualsEqualsToken,
  ])
  let found: string | undefined
  const walk = (n: TsNode): void => {
    if (found !== undefined) return
    if (ts.isBinaryExpression(n) && cmpOps.has(n.operatorToken.kind)) {
      const l = getSideTsField(n.left)
      const r = getSideTsField(n.right)
      if (l && r && l.side !== r.side && l.field === r.field) {
        found = l.field
        return
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(body)
  return found
}

const isAsyncFnNode = (ts: TsModule, fn: import("typescript").FunctionLikeDeclarationBase): boolean =>
  ts.canHaveModifiers(fn) && (ts.getModifiers(fn)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)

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
  if (isAsyncFnNode(ts, fn)) return false
  if (fn.parameters.length !== 2 || !ts.isIdentifier(fn.parameters[0]!.name) || !ts.isIdentifier(fn.parameters[1]!.name) || !fn.body) return false
  const [pA, pB, bodyText] = [fn.parameters[0]!.name.text, fn.parameters[1]!.name.text, fn.body.getText(sf)]
  const fieldSorts = new Map<string, SmtSort>([...resolveParamFieldSorts(ts, sf, fn.parameters[0]!), ...resolveParamFieldSorts(ts, sf, fn.parameters[1]!)])
  const fields = [
    ...new Set([...bodyText.matchAll(new RegExp(`\\b(?:${escRe(pA)}|${escRe(pB)})\\.([A-Za-z_][A-Za-z0-9_]*)`, "g"))].flatMap((m) => (m[1] !== undefined ? [m[1]] : []))),
  ]
  const usesObj = fields.length > 0 && new RegExp(`\\breturn\\s+(?:[^;]*\\?\\s*)?(?:${escRe(pA)}|${escRe(pB)})\\b(?![.\\[])`).test(bodyText)
  const targetFields = usesObj ? [...new Set([...fields, ...fieldSorts.keys(), "val"])] : [undefined]
  const vars = new Set<string>(),
    eqs = crdtCheckEqs(ts, sf, fn.body, pA, pB, targetFields, vars, fieldSorts)
  if (eqs.length > 0 && vars.size > 0) {
    const hasString = [...vars].some((v) => sortForReplicaVar(v, fieldSorts) === "String")
    const hasMul = eqs.some((q) => q.includes("(* "))
    const logic = hasString ? "ALL" : hasMul ? "QF_NRA" : "QF_LRA"
    const allVars = [...new Set([...vars, ...[...vars].map((v) => (v.startsWith("a") ? `b${v.slice(1)}` : `a${v.slice(1)}`))])]
    const extra = allVars.includes("a_id") && allVars.includes("b_id") ? [`(assert (not (= a_id b_id)))`] : []
    const smt = [
      `(set-logic ${logic})`,
      ...allVars.map((v) => `(declare-const ${v} ${sortForReplicaVar(v, fieldSorts)})`),
      ...extra,
      `(assert (not (and ${eqs.join(" ")})))`,
      "(check-sat)",
      "(get-model)",
    ].join("\n")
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
  const tsField = findCrdtTsComparison(ts, fn.body, pA, pB)
  const hasTie = new RegExp(
    `(?:${escRe(pA)}\\.(?:id|nodeId|clientId|peerId|actor|site|val|value)\\s*[<>]=?|${escRe(pB)}\\.(?:id|nodeId|clientId|peerId|actor|site|val|value)\\s*[<>]=?|Math\\.max\\()`
  ).test(bodyText)
  if (tsField !== undefined && !hasTie)
    findings.push({
      code: "crdt-merge-non-commutative",
      severity: "error",
      line: lineOf(sf, fn),
      subject: name,
      message: `CRDT merge function '${name}' is not commutative when '${tsField}' ties (missing deterministic node/id tie-breaker).`,
      counterexample: `${pA}.${tsField} === ${pB}.${tsField} -> merge(${pA}, ${pB}) !== merge(${pB}, ${pA})`,
    })
  return false
}
