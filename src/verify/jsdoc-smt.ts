// lemmascript-exempt(io-adapter): Z3 QF_LIA invariant compilation and verification helper for @screenproof-invariant JSDoc tags.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { lineOf, unwrapExpr, type TsModule, type TsSourceFile } from "./ast-utils"
import type { VcCache } from "./cache"
import { runZ3Smt2 } from "./smt"

type FnLike = import("typescript").FunctionLikeDeclarationBase
type Expr = import("typescript").Expression

export interface JsdocSmtCtx {
  readonly ts: TsModule
  readonly skipSmt?: boolean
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
  "&&": "and",
  "||": "or",
}

const identToSmt = (u: import("typescript").Identifier, vars: Set<string>): string => {
  vars.add(u.text)
  return u.text
}
const boolKw = (ts: TsModule, kind: import("typescript").SyntaxKind): string | undefined =>
  kind === ts.SyntaxKind.TrueKeyword ? "true" : kind === ts.SyntaxKind.FalseKeyword ? "false" : undefined
const litOrIdentToSmt = (ts: TsModule, u: Expr, vars: Set<string>): string | undefined =>
  ts.isNumericLiteral(u) ? u.text : (boolKw(ts, u.kind) ?? (ts.isIdentifier(u) ? identToSmt(u, vars) : undefined))
const unaryToSmt = (ts: TsModule, u: import("typescript").PrefixUnaryExpression, vars: Set<string>): string | undefined => {
  const inner = exprToSmt(ts, u.operand, vars)
  if (inner === undefined) return undefined
  return u.operator === ts.SyntaxKind.MinusToken ? `(- ${inner})` : u.operator === ts.SyntaxKind.ExclamationToken ? `(not ${inner})` : undefined
}
const fmtBinarySmt = (op: string, l: string | undefined, r: string | undefined): string | undefined => (l !== undefined && r !== undefined ? `(${op} ${l} ${r})` : undefined)
const binaryToSmt = (ts: TsModule, b: import("typescript").BinaryExpression, vars: Set<string>): string | undefined => {
  const op = SMT_OPS[b.operatorToken.getText()]
  return op === undefined ? undefined : fmtBinarySmt(op, exprToSmt(ts, b.left, vars), exprToSmt(ts, b.right, vars))
}
const exprToSmt = (ts: TsModule, expr: Expr, vars: Set<string>): string | undefined => {
  const u = unwrapExpr(ts, expr)
  return litOrIdentToSmt(ts, u, vars) ?? (ts.isPrefixUnaryExpression(u) ? unaryToSmt(ts, u, vars) : ts.isBinaryExpression(u) ? binaryToSmt(ts, u, vars) : undefined)
}
const singleReturnExpr = (ts: TsModule, block: import("typescript").Block): Expr | undefined => {
  const first = block.statements.length === 1 ? block.statements[0] : undefined
  return first !== undefined && ts.isReturnStatement(first) ? first.expression : undefined
}
const extractReturnExpr = (ts: TsModule, fnNode: FnLike): Expr | undefined =>
  fnNode.body === undefined ? undefined : ts.isBlock(fnNode.body) ? singleReturnExpr(ts, fnNode.body) : fnNode.body
const parseInvariantPart = (ts: TsModule, src: string, vars: Set<string>): string | undefined => {
  const stmt = ts.createSourceFile("__inv.ts", `const __v = (${src});`, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS).statements[0]
  const init = stmt !== undefined && ts.isVariableStatement(stmt) ? stmt.declarationList.declarations[0]?.initializer : undefined
  return init !== undefined ? exprToSmt(ts, init, vars) : undefined
}
const buildInvariantSmt = (vars: Set<string>, preSmt: string | undefined, retSmt: string, postSmt: string): string => {
  vars.add("result")
  const decls = [...vars].map((v) => `(declare-const ${v} Int)`).join("\n")
  return `(set-logic QF_LIA)\n${decls}\n${preSmt !== undefined ? `(assert ${preSmt})\n` : ""}(assert (= result ${retSmt}))\n(assert (not ${postSmt}))\n(check-sat)\n`
}
const parsePreSmt = (ts: TsModule, parts: readonly string[], vars: Set<string>): string | undefined =>
  parts.length === 2 ? parseInvariantPart(ts, parts[0] ?? "", vars) : undefined
const parsePostSmt = (ts: TsModule, parts: readonly string[], vars: Set<string>): string | undefined => parseInvariantPart(ts, parts[parts.length - 1] ?? "", vars)
const finalizeCompiled = (
  vars: Set<string>,
  hasPre: boolean,
  preSmt: string | undefined,
  retSmt: string,
  postSmt: string | undefined,
  invExpr: string
): { readonly smt2: string } | { readonly reason: string } => {
  if (postSmt === undefined) return { reason: `invariant "${invExpr}" is outside supported linear/boolean subset` }
  if (hasPre && preSmt === undefined) return { reason: `precondition in "${invExpr}" is outside supported subset` }
  return { smt2: buildInvariantSmt(vars, preSmt, retSmt, postSmt) }
}
const compileParts = (ts: TsModule, parts: readonly string[], invExpr: string, retSmt: string, vars: Set<string>): { readonly smt2: string } | { readonly reason: string } =>
  parts.length > 2
    ? { reason: `unsupported nested implication in "${invExpr}"` }
    : finalizeCompiled(vars, parts.length === 2, parsePreSmt(ts, parts, vars), retSmt, parsePostSmt(ts, parts, vars), invExpr)
const compileInvariantQuery = (ts: TsModule, invExpr: string, fnNode: FnLike): { readonly smt2: string } | { readonly reason: string } => {
  const retExpr = extractReturnExpr(ts, fnNode)
  const vars = new Set<string>()
  const retSmt = retExpr !== undefined ? exprToSmt(ts, retExpr, vars) : undefined
  if (retSmt === undefined) return { reason: "function body is outside single-return linear/boolean SMT subset" }
  return compileParts(
    ts,
    invExpr.split("=>").map((s) => s.trim()),
    invExpr,
    retSmt,
    vars
  )
}
const pushTrust = (ctx: JsdocSmtCtx, sf: TsSourceFile, fnName: string, reason: string, mitigation: string): void => {
  ctx.trustBoundary.push({ surface: `jsdoc-invariant:${sf.fileName}:${fnName}`, reason, mitigation })
}
const optCe = (model: string | undefined): { readonly counterexample?: string } => (model !== undefined ? { counterexample: model.slice(0, 200) } : {})
const recordSmtResult = (ctx: JsdocSmtCtx, sf: TsSourceFile, fnName: string, fnNode: FnLike, invExpr: string, res: Awaited<ReturnType<typeof runZ3Smt2>>): void => {
  if (res.status === "unsat") {
    ctx.proved.push({ subject: `${sf.fileName}:${fnName}`, property: invExpr, level: "smt-proved", detail: "Verified via Z3 QF_LIA" })
    return
  }
  if (res.status === "sat") {
    ctx.findings.push({
      severity: "error",
      code: "core/jsdoc-invariant-violation",
      location: `${sf.fileName}:${lineOf(sf, fnNode)}`,
      message: `@screenproof-invariant "${invExpr}" on "${fnName}" is refuted by Z3.`,
      remediation: "Strengthen preconditions or fix the implementation so the invariant holds for all inputs.",
      level: "smt-proved",
      ...optCe(res.model),
    })
    return
  }
  pushTrust(ctx, sf, fnName, res.reason ?? `Z3 returned ${res.status}`, "Verify invariant with property tests.")
}
const smtOpts = (ctx: JsdocSmtCtx) => ({
  logic: "QF_LIA",
  ruleId: "core/jsdoc-invariant-violation",
  ...(ctx.cache !== undefined ? { cache: ctx.cache } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
})
/** Verify one `@screenproof-invariant` expression on a single-return function via Z3 QF_LIA. */
export const verifyJsdocInvariant = async (ctx: JsdocSmtCtx, sf: TsSourceFile, fnName: string, fnNode: FnLike, invExpr: string): Promise<void> => {
  if (ctx.skipSmt === true) return pushTrust(ctx, sf, fnName, `SMT skipped for @screenproof-invariant ${invExpr}.`, "Run without --skip-smt.")
  const compiled = compileInvariantQuery(ctx.ts, invExpr, fnNode)
  if ("reason" in compiled) return pushTrust(ctx, sf, fnName, compiled.reason, "Simplify invariant to linear arithmetic or test at runtime.")
  ctx.coveredRuleIds.add("core/jsdoc-invariant-violation")
  recordSmtResult(ctx, sf, fnName, fnNode, invExpr, await runZ3Smt2(compiled.smt2, smtOpts(ctx)))
}
