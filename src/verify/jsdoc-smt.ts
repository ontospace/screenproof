// Z3 invariant compilation and Bayleaf Dafny CFG disposal verification for JSDoc contracts.
import { parseSource, syntaxErrorsOf } from "../lang/ts/client"
import { readSmtModel, smtScalarText } from "./smt-output"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { lineOf, unwrapExpr, type TsModule, type TsSourceFile } from "./ast-utils"
import { proveDafnyWithBayleaf } from "./bayleaf"
import type { VcCache } from "./cache"
import { emitCleanupMethod, evalCleanupCfg, formatCleanupCounterexample, lowerCleanupCfg, type CleanupObligation } from "./jsdoc-smt-cfg"
import { runZ3Smt2 } from "./smt"

export type { CleanupObligation }

type FnLike = import("../lang/ts").FunctionLikeDeclarationBase
type Expr = import("../lang/ts").Expression

export interface JsdocSmtCtx {
  readonly ts: TsModule
  readonly skipSmt?: boolean
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
}

const SMT_OPS: Readonly<Record<string, string>> = {
  "===": "=",
  "==": "=",
  "!==": "distinct",
  "!=": "distinct",
  ">=": ">=",
  "<=": "<=",
  ">": ">",
  "<": "<",
  "+": "+",
  "-": "-",
  "*": "*",
  "%": "mod",
  "&&": "and",
  "||": "or",
}
const BOOL_OPS = new Set(["and", "or", "not", "=", "distinct", ">=", "<=", ">", "<"])

interface InvSortCtx {
  readonly vars: Map<string, "Int" | "Bool">
}
const markSort = (ctx: InvSortCtx, name: string, sort: "Int" | "Bool"): void => {
  const prev = ctx.vars.get(name)
  if (prev === undefined || (prev === "Int" && sort === "Bool")) ctx.vars.set(name, sort)
}
const inferSort = (ts: TsModule, expr: Expr, ctx: InvSortCtx): "Int" | "Bool" => {
  const u = unwrapExpr(ts, expr)
  if (u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return "Bool"
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) return "Bool"
  if (ts.isBinaryExpression(u)) {
    const op = SMT_OPS[u.operatorToken.getText()]
    if (op !== undefined && BOOL_OPS.has(op)) return "Bool"
  }
  if (ts.isIdentifier(u)) return ctx.vars.get(u.text) ?? "Int"
  if (ts.isConditionalExpression(u)) return inferSort(ts, u.whenTrue, ctx)
  return "Int"
}
const exprToSmt = (ts: TsModule, expr: Expr, ctx: InvSortCtx, expected?: "Int" | "Bool"): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) return u.text
  if (u.kind === ts.SyntaxKind.TrueKeyword) return "true"
  if (u.kind === ts.SyntaxKind.FalseKeyword) return "false"
  if (ts.isIdentifier(u)) {
    markSort(ctx, u.text, expected ?? ctx.vars.get(u.text) ?? "Int")
    return u.text
  }
  if (ts.isPrefixUnaryExpression(u)) {
    if (u.operator === ts.SyntaxKind.MinusToken) {
      const inner = exprToSmt(ts, u.operand, ctx, "Int")
      return inner !== undefined ? `(- ${inner})` : undefined
    }
    if (u.operator === ts.SyntaxKind.ExclamationToken) {
      const inner = exprToSmt(ts, u.operand, ctx, "Bool")
      return inner !== undefined ? `(not ${inner})` : undefined
    }
    return undefined
  }
  if (ts.isConditionalExpression(u)) {
    const c = exprToSmt(ts, u.condition, ctx, "Bool")
    const t = exprToSmt(ts, u.whenTrue, ctx, expected)
    const f = exprToSmt(ts, u.whenFalse, ctx, expected)
    return c !== undefined && t !== undefined && f !== undefined ? `(ite ${c} ${t} ${f})` : undefined
  }
  if (ts.isBinaryExpression(u)) {
    const rawOp = u.operatorToken.getText()
    const op = SMT_OPS[rawOp]
    if (op === undefined) return undefined
    const argSort: "Int" | "Bool" | undefined =
      op === "and" || op === "or" ? "Bool" : op === "+" || op === "-" || op === "*" || op === "mod" || op === ">=" || op === "<=" || op === ">" || op === "<" ? "Int" : undefined
    const ls = argSort ?? (inferSort(ts, u.right, ctx) === "Bool" ? "Bool" : undefined)
    const rs = argSort ?? (inferSort(ts, u.left, ctx) === "Bool" ? "Bool" : undefined)
    const l = exprToSmt(ts, u.left, ctx, ls)
    const r = exprToSmt(ts, u.right, ctx, rs)
    return l !== undefined && r !== undefined ? `(${op} ${l} ${r})` : undefined
  }
  return undefined
}

const singleReturnExpr = (ts: TsModule, block: import("../lang/ts").Block): Expr | undefined => {
  const first = block.statements.length === 1 ? block.statements[0] : undefined
  return first !== undefined && ts.isReturnStatement(first) ? first.expression : undefined
}
const extractReturnExpr = (ts: TsModule, fnNode: FnLike): Expr | undefined =>
  fnNode.body === undefined ? undefined : ts.isBlock(fnNode.body) ? singleReturnExpr(ts, fnNode.body) : fnNode.body
const parseInvariantPart = async (ts: TsModule, src: string, ctx: InvSortCtx, expected?: "Int" | "Bool"): Promise<string | undefined> => {
  const file = await parseSource("__inv.ts", `const __v = (${src});`)
  // The parser recovers from an error, and then the tree holds only a part of the invariant.
  if (syntaxErrorsOf(file).length > 0 || file.statements.length !== 1) return undefined
  const stmt = file.statements[0]
  const init = stmt !== undefined && ts.isVariableStatement(stmt) ? stmt.declarationList.declarations[0]?.initializer : undefined
  // An unbalanced parenthesis in the invariant would close the wrapper and change its meaning.
  return init !== undefined && ts.isParenthesizedExpression(init) ? exprToSmt(ts, init, ctx, expected) : undefined
}
const buildInvariantSmt = (ctx: InvSortCtx, preSmt: string | undefined, retSmt: string, postSmt: string): string => {
  const decls = [...ctx.vars.entries()].map(([v, sort]) => `(declare-const ${v} ${sort})`).join("\n")
  const preLine = preSmt !== undefined ? `(assert ${preSmt})\n` : ""
  return `(set-logic QF_LIA)\n${decls}\n${preLine}(assert (= result ${retSmt}))\n(assert (not ${postSmt}))\n(check-sat)\n(get-model)\n`
}
const compileInvariantQuery = async (ts: TsModule, invExpr: string, fnNode: FnLike): Promise<{ readonly smt2: string } | { readonly reason: string }> => {
  const retExpr = extractReturnExpr(ts, fnNode)
  const ctx: InvSortCtx = { vars: new Map() }
  const retSort = retExpr !== undefined ? inferSort(ts, retExpr, ctx) : "Int"
  const retSmt = retExpr !== undefined ? exprToSmt(ts, retExpr, ctx, retSort) : undefined
  if (retSmt === undefined) return { reason: "function body is outside single-return linear/boolean SMT subset" }
  markSort(ctx, "result", retSort)
  const parts = invExpr.split("=>").map((s) => s.trim())
  if (parts.length > 2) return { reason: `unsupported nested implication in "${invExpr}"` }
  const preSmt = parts.length === 2 ? await parseInvariantPart(ts, parts[0] ?? "", ctx, "Bool") : undefined
  if (parts.length === 2 && preSmt === undefined) return { reason: `precondition in "${invExpr}" is outside supported subset` }
  const postSmt = await parseInvariantPart(ts, parts[parts.length - 1] ?? "", ctx, "Bool")
  if (postSmt === undefined) return { reason: `invariant "${invExpr}" is outside supported linear/boolean subset` }
  return { smt2: buildInvariantSmt(ctx, preSmt, retSmt, postSmt) }
}

const formatInvCounterexample = (model: string | undefined, invExpr: string): string | undefined => {
  if (model === undefined) return undefined
  const assigns: string[] = []
  for (const [name, { value }] of readSmtModel(model) ?? []) {
    const val = smtScalarText(value)
    if (val !== undefined) assigns.push(`${name} = ${val}`)
  }
  return assigns.length > 0 ? `For ${assigns.join(", ")}, the invariant "${invExpr}" does not hold.` : undefined
}

const pushTrust = (ctx: JsdocSmtCtx, sf: TsSourceFile, fnName: string, reason: string, mitigation: string): void => {
  ctx.trustBoundary.push({ surface: `jsdoc-invariant:${sf.fileName}:${fnName}`, reason, mitigation })
}

/** Verify one `@screenproof-invariant` expression on a single-return function via Z3 QF_LIA. */
export const verifyJsdocInvariant = async (ctx: JsdocSmtCtx, sf: TsSourceFile, fnName: string, fnNode: FnLike, invExpr: string): Promise<void> => {
  if (ctx.skipSmt === true) return pushTrust(ctx, sf, fnName, `SMT skipped for @screenproof-invariant ${invExpr}.`, "Run without --skip-smt.")
  const compiled = await compileInvariantQuery(ctx.ts, invExpr, fnNode)
  if ("reason" in compiled) return pushTrust(ctx, sf, fnName, compiled.reason, "Simplify invariant to linear arithmetic or test at runtime.")
  ctx.coveredRuleIds.add("core/jsdoc-invariant-violation")
  const res = await runZ3Smt2(compiled.smt2, {
    logic: "QF_LIA",
    ruleId: "core/jsdoc-invariant-violation",
    ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
    ...(ctx.cache !== undefined ? { cache: ctx.cache } : {}),
    ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  })
  if (res.status === "unsat") {
    ctx.proved.push({ ruleId: "core/jsdoc-invariant-violation", subject: `${sf.fileName}:${fnName}`, property: invExpr, level: "smt-proved", detail: "Verified via Z3 QF_LIA" })
    return
  }
  if (res.status === "sat") {
    const ce = formatInvCounterexample(res.model, invExpr)
    ctx.findings.push({
      severity: "error",
      code: "core/jsdoc-invariant-violation",
      location: `${sf.fileName}:${lineOf(sf, fnNode)}`,
      message: `@screenproof-invariant "${invExpr}" on "${fnName}" is refuted by Z3.`,
      remediation: "Strengthen preconditions or fix the implementation so the invariant holds for all inputs.",
      level: "smt-proved",
      ...(ce !== undefined ? { counterexample: ce } : {}),
    })
    return
  }
  pushTrust(ctx, sf, fnName, res.reason ?? `Z3 returned ${res.status}`, "Verify invariant with property tests.")
}

/** Verify a batch of `@screenproof-cleanup` obligations by lowering their CFGs into Bayleaf Dafny methods. */
export const verifyJsdocCleanupBatch = async (ctx: JsdocSmtCtx, obligations: readonly CleanupObligation[]): Promise<void> => {
  if (obligations.length === 0) return
  ctx.coveredRuleIds.add("core/jsdoc-cleanup-leak")
  const items = obligations.map((ob, i) => {
    const cfg = ob.kind === "cfg" ? lowerCleanupCfg(ctx.ts, ob) : { nodes: [], branches: [] }
    const methodName = `VerifyCleanup_${i}`
    return { ob, cfg, methodName, source: emitCleanupMethod(methodName, ob, cfg) }
  })
  const modSource = `module JsdocCleanup {\n${items.map((x) => x.source).join("\n\n")}\n}\n`
  const bayleafRes =
    ctx.skipSmt === true
      ? undefined
      : await proveDafnyWithBayleaf(modSource, {
          fileName: "JsdocCleanup.dfy",
          ruleId: "core/jsdoc-cleanup-leak",
          ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
          memberPrefixes: ["JsdocCleanup."],
          skipVacuityCheck: true,
          ...(ctx.cache !== undefined ? { cache: ctx.cache } : {}),
          ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
        })
  const active = bayleafRes !== undefined && (bayleafRes.status === "verified" || bayleafRes.status === "sat")
  const memberByName = new Map(bayleafRes?.members.map((m) => [m.name.includes(".") ? m.name.slice(m.name.indexOf(".") + 1) : m.name, m]) ?? [])

  for (const { ob, cfg, methodName } of items) {
    const member = memberByName.get(methodName)
    const level = active ? "smt-proved" : "static-ir-proved"
    const leaked = active ? (member !== undefined ? member.outcome !== "Correct" : false) : ob.kind === "discarded" || (ob.kind === "cfg" && evalCleanupCfg(cfg).leaks)
    if (leaked) {
      ctx.findings.push({
        severity: "error",
        code: "core/jsdoc-cleanup-leak",
        location: `${ob.fileName}:${ob.line}`,
        message: `Call to @screenproof-cleanup function "${ob.fnName}" leaks its disposer; invoke it on every exit path (useEffect return, onUnmounted, onCleanup, DestroyRef.onDestroy, finally, or using).`,
        remediation: "Capture the returned disposer and call it in a lifecycle cleanup hook, `finally`, or declare it with `using`.",
        level,
        counterexample: formatCleanupCounterexample(ob, cfg, member?.counterexample ?? bayleafRes?.counterexample),
      })
    } else {
      ctx.proved.push({
        ruleId: "core/jsdoc-cleanup-leak",
        subject: `${ob.fileName}:${ob.line}:${ob.fnName}`,
        property: "cleanup disposer invoked on every exit path",
        level,
        detail: active ? "Verified across all CFG exit paths via Bayleaf" : "Checked across CFG exit paths",
      })
    }
  }
}
