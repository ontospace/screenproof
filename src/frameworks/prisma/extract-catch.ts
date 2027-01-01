// P2002 catch-clause IR extraction using ts-dataflow isKnownConstantBool and fail-closed throw/fallthrough checks.
import { extractRacePlan } from "./race-source"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode } from "../../verify/ast-utils"
import type { CatchRecoveryAction, ExtractCtx, PrismaCall, PrismaCatchIr, PrismaRaceIr } from "./extract-helpers"
import { enclosingTxInfo, extractCallSubKeys, hasIgnoreComment, isFn, parsePrismaCall, pushOb, walkLocal } from "./extract-helpers"

const PRISMA_RETRY_READ_METHODS = new Set(["findUnique", "findFirst", "findUniqueOrThrow", "findFirstOrThrow", "upsert", "update"])

const isCatchCodeAccess = (ts: TsModule, raw: TsExpression, catchParam: string): boolean => {
  const e = unwrapExpr(ts, raw)
  return (
    ts.isPropertyAccessExpression(e) &&
    e.name.text === "code" &&
    ts.isIdentifier(unwrapExpr(ts, e.expression)) &&
    (unwrapExpr(ts, e.expression) as import("../../lang/ts").Identifier).text === catchParam
  )
}

const strLitVal = (ts: TsModule, raw: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, raw)
  return ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e) ? e.text : undefined
}

const constLitVal = (ts: TsModule, raw: TsExpression): string | number | boolean | null | undefined => {
  const e = unwrapExpr(ts, raw)
  if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return e.kind === ts.SyntaxKind.TrueKeyword
  return e.kind === ts.SyntaxKind.NullKeyword ? null : ts.isNumericLiteral(e) ? Number(e.text) : strLitVal(ts, e)
}

const combineBool = (isAnd: boolean, l: boolean | undefined, r: boolean | undefined): boolean | undefined =>
  isAnd ? (l === false || r === false ? false : l && r ? true : undefined) : l || r ? true : l === false && r === false ? false : undefined

const evalConstBool = async (ctx: ExtractCtx, raw: TsExpression): Promise<boolean | undefined> => {
  const { ts } = ctx
  const e = unwrapExpr(ts, raw)
  const known = await ctx.prog?.isKnownConstantBool(e)
  if (known !== undefined) return known
  const lit = constLitVal(ts, e)
  if (lit !== undefined) return Boolean(lit)
  if (ts.isIdentifier(e) && e.text === "undefined") return false
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
    const inner = await evalConstBool(ctx, e.operand)
    return inner === undefined ? undefined : !inner
  }
  if (!ts.isBinaryExpression(e)) return undefined
  const op = e.operatorToken.kind
  if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
    return combineBool(op === ts.SyntaxKind.AmpersandAmpersandToken, await evalConstBool(ctx, e.left), await evalConstBool(ctx, e.right))
  }
  const [lv, rv] = [constLitVal(ts, e.left), constLitVal(ts, e.right)]
  if (lv === undefined || rv === undefined) return undefined
  if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken) return lv === rv
  return op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken ? lv !== rv : undefined
}

const matchCodeComparison = async (ctx: ExtractCtx, raw: TsExpression, catchParam: string): Promise<{ readonly code: string; readonly negated: boolean } | undefined> => {
  const { ts } = ctx
  const e = unwrapExpr(ts, raw)
  if ((await evalConstBool(ctx, e)) === false) return undefined
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
    const inner = await matchCodeComparison(ctx, e.operand, catchParam)
    return inner !== undefined ? { code: inner.code, negated: !inner.negated } : undefined
  }
  if (!ts.isBinaryExpression(e)) return undefined
  const op = e.operatorToken.kind
  if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
    if ((await evalConstBool(ctx, e.left)) === false || (await evalConstBool(ctx, e.right)) === false) return undefined
    const l = await matchCodeComparison(ctx, e.left, catchParam)
    if (l !== undefined && !l.negated) return l
    const r = await matchCodeComparison(ctx, e.right, catchParam)
    return r !== undefined && !r.negated ? r : undefined
  }
  if (op === ts.SyntaxKind.BarBarToken) {
    if ((await evalConstBool(ctx, e.left)) === true || (await evalConstBool(ctx, e.right)) === true) return undefined
    const l = await matchCodeComparison(ctx, e.left, catchParam)
    if (l !== undefined && l.negated) return l
    const r = await matchCodeComparison(ctx, e.right, catchParam)
    return r !== undefined && r.negated ? r : undefined
  }
  const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
  const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
  if (!isEq && !isNeq) return undefined
  const code = (isCatchCodeAccess(ts, e.left, catchParam) ? strLitVal(ts, e.right) : undefined) ?? (isCatchCodeAccess(ts, e.right, catchParam) ? strLitVal(ts, e.left) : undefined)
  return code !== undefined ? { code, negated: isNeq } : undefined
}

const stmtListOf = (ts: TsModule, stmt: import("../../lang/ts").Statement): readonly import("../../lang/ts").Statement[] => (ts.isBlock(stmt) ? stmt.statements : [stmt])

const hasRetryReadCall = async (ctx: ExtractCtx, node: TsNode): Promise<boolean> => {
  let found = false
  await walkLocal(ctx.ts, node, async (n) => {
    const p = await parsePrismaCall(ctx, n)
    if (p !== undefined && PRISMA_RETRY_READ_METHODS.has(p.method)) found = true
  })
  return found
}

const isNullCheckedIdent = (ts: TsModule, raw: TsExpression, name: string): boolean => {
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return e.text === name
  if (ts.isBinaryExpression(e)) {
    const op = e.operatorToken.kind
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    if (!isNeq) return false
    const l = unwrapExpr(ts, e.left)
    const r = unwrapExpr(ts, e.right)
    const isNullish = (n: TsExpression): boolean => n.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(n) && n.text === "undefined")
    return (ts.isIdentifier(l) && l.text === name && isNullish(r)) || (ts.isIdentifier(r) && r.text === name && isNullish(l))
  }
  return false
}

const stmtsReturnBoundVar = (ts: TsModule, stmts: readonly import("../../lang/ts").Statement[], name: string): boolean =>
  stmts.some(
    (s) =>
      ts.isReturnStatement(s) &&
      s.expression !== undefined &&
      ts.isIdentifier(unwrapExpr(ts, s.expression)) &&
      (unwrapExpr(ts, s.expression) as import("../../lang/ts").Identifier).text === name
  )

const hasBoundRetryReturn = async (ctx: ExtractCtx, stmts: readonly import("../../lang/ts").Statement[]): Promise<boolean> => {
  const bound = new Set<string>()
  for (const s of stmts) {
    if (ctx.ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations) {
        if (ctx.ts.isIdentifier(d.name) && d.initializer !== undefined && (await hasRetryReadCall(ctx, d.initializer))) bound.add(d.name.text)
      }
      continue
    }
    if (ctx.ts.isIfStatement(s)) {
      for (const name of bound) {
        if (isNullCheckedIdent(ctx.ts, s.expression, name) && stmtsReturnBoundVar(ctx.ts, stmtListOf(ctx.ts, s.thenStatement), name)) return true
      }
    }
  }
  return false
}

const classifyRecoveryStmts = async (ctx: ExtractCtx, stmts: readonly import("../../lang/ts").Statement[]): Promise<CatchRecoveryAction> => {
  let sawRetry = false
  for (const s of stmts) {
    if (ctx.ts.isThrowStatement(s)) return "rethrow"
    if (ctx.ts.isReturnStatement(s)) return "return"
    if (ctx.ts.isContinueStatement(s)) return "continue"
    if (ctx.ts.isBlock(s)) {
      const inner = await classifyRecoveryStmts(ctx, s.statements)
      if (inner === "retry-read") sawRetry = true
      else if (inner !== "none") return inner
      continue
    }
    if (await hasRetryReadCall(ctx, s)) sawRetry = true
  }
  return sawRetry ? "retry-read" : "none"
}

const stmtsAlwaysThrow = async (ctx: ExtractCtx, stmts: readonly import("../../lang/ts").Statement[]): Promise<boolean> => {
  for (const s of stmts) {
    if (ctx.ts.isReturnStatement(s) || ctx.ts.isContinueStatement(s)) return false
    if (ctx.ts.isThrowStatement(s)) return true
    if (ctx.ts.isBlock(s) && (await stmtsAlwaysThrow(ctx, s.statements))) return true
    if (ctx.ts.isIfStatement(s) && (await evalConstBool(ctx, s.expression)) === true && (await stmtsAlwaysThrow(ctx, stmtListOf(ctx.ts, s.thenStatement)))) return true
    if (
      ctx.ts.isIfStatement(s) &&
      s.elseStatement !== undefined &&
      (await stmtsAlwaysThrow(ctx, stmtListOf(ctx.ts, s.thenStatement))) &&
      (await stmtsAlwaysThrow(ctx, stmtListOf(ctx.ts, s.elseStatement)))
    ) {
      return true
    }
  }
  return false
}

const inspectCatchClause = async (ctx: ExtractCtx, clause: import("../../lang/ts").CatchClause): Promise<PrismaCatchIr> => {
  const paramNode = clause.variableDeclaration?.name
  const catchParam = paramNode !== undefined && ctx.ts.isIdentifier(paramNode) ? paramNode.text : undefined
  if (catchParam === undefined) return { present: true, checksCodeEq: false, recoveryAction: "none", fallsThroughToRethrow: await stmtsAlwaysThrow(ctx, clause.block.statements) }
  const stmts = clause.block.statements
  for (let i = 0; i < stmts.length; i += 1) {
    const s = stmts[i]!
    if (!ctx.ts.isIfStatement(s)) continue
    const cmp = await matchCodeComparison(ctx, s.expression, catchParam)
    if (cmp === undefined) continue
    if (!cmp.negated) {
      const thenStmts = stmtListOf(ctx.ts, s.thenStatement)
      const action = await classifyRecoveryStmts(ctx, thenStmts)
      const recovered = action === "retry-read" && (await hasBoundRetryReturn(ctx, thenStmts))
      const fallsThrough = !recovered && (action === "none" || action === "retry-read") && (await stmtsAlwaysThrow(ctx, stmts.slice(i + 1)))
      return { present: true, catchParam, checksCodeEq: true, comparedCode: cmp.code, recoveryAction: action, fallsThroughToRethrow: fallsThrough }
    }
    if (await stmtsAlwaysThrow(ctx, stmtListOf(ctx.ts, s.thenStatement))) {
      const afterStmts = s.elseStatement !== undefined ? [...stmtListOf(ctx.ts, s.elseStatement), ...stmts.slice(i + 1)] : stmts.slice(i + 1)
      const action = await classifyRecoveryStmts(ctx, afterStmts)
      return { present: true, catchParam, checksCodeEq: true, comparedCode: cmp.code, recoveryAction: action, fallsThroughToRethrow: action === "rethrow" }
    }
  }
  return { present: true, catchParam, checksCodeEq: false, recoveryAction: "none", fallsThroughToRethrow: await stmtsAlwaysThrow(ctx, stmts) }
}

/** Inspect the nearest enclosing `try/catch` (within the same function) for a `.code === "P2002"` recovery guard. */
export const extractEnclosingCatchIr = async (ctx: ExtractCtx, node: TsNode): Promise<PrismaCatchIr> => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && !isFn(ctx.ts, cur)) {
    if (ctx.ts.isTryStatement(cur) && cur.catchClause !== undefined) return await inspectCatchClause(ctx, cur.catchClause)
    cur = cur.parent
  }
  return { present: false, checksCodeEq: false, recoveryAction: "none", fallsThroughToRethrow: false }
}

export const catchIrHandlesP2002 = (c: PrismaCatchIr): boolean =>
  c.present &&
  c.checksCodeEq &&
  c.comparedCode === "P2002" &&
  !c.fallsThroughToRethrow &&
  (c.recoveryAction === "return" || c.recoveryAction === "retry-read" || c.recoveryAction === "continue")

/** Check create-first `try { ... create(...) } catch (e) { ... }` sites that attempt P2002 handling or retry reads. */
export const checkCreateFirstCatchRecovery = async (ctx: ExtractCtx, createCall: PrismaCall): Promise<void> => {
  if (hasIgnoreComment(ctx, createCall.node)) return
  let cur: TsNode | undefined = createCall.node.parent
  let tryNode: import("../../lang/ts").TryStatement | undefined
  while (cur !== undefined && !isFn(ctx.ts, cur)) {
    if (ctx.ts.isTryStatement(cur) && cur.catchClause !== undefined) {
      tryNode = cur
      break
    }
    cur = cur.parent
  }
  if (tryNode?.catchClause === undefined) return
  const catchBlock = tryNode.catchClause.block
  let hasP2002Lit = false
  let catchRead: PrismaCall | undefined
  await walkLocal(ctx.ts, catchBlock, async (n) => {
    if (ctx.ts.isStringLiteralLike(n) && n.text === "P2002") hasP2002Lit = true
    const p = await parsePrismaCall(ctx, n)
    if (catchRead === undefined && p !== undefined && p.model === createCall.model && PRISMA_RETRY_READ_METHODS.has(p.method)) catchRead = p
  })
  if (!hasP2002Lit && catchRead === undefined) return
  const tx = await enclosingTxInfo(ctx, createCall.node)
  const catchInfo = await inspectCatchClause(ctx, tryNode.catchClause)
  const raceIr: PrismaRaceIr = {
    model: createCall.model,
    findMethod: catchRead?.method ?? "create",
    findWhereKeys: catchRead !== undefined ? extractCallSubKeys(ctx, catchRead.node, "where") : [],
    createDataKeys: extractCallSubKeys(ctx, createCall.node, "data"),
    isUpsert: false,
    inTransaction: tx.inTransaction,
    txIsolation: tx.txIsolation,
    findUsesTxClient: tx.cbParam !== undefined && catchRead?.clientText === tx.cbParam,
    createUsesTxClient: tx.cbParam !== undefined && createCall.clientText === tx.cbParam,
    guardChecksAbsent: true,
    catchInfo,
    plan: await extractRacePlan(ctx, createCall),
  }
  const safe = catchIrHandlesP2002(catchInfo)
  const mode = safe ? "UniqueConstraintRetry" : "UnguardedFindThenCreate"
  const subject = `${createCall.clientText}.${createCall.model}.create`
  const msg = safe
    ? `Create on "${createCall.model}" recovers from P2002 unique conflicts.`
    : `Create on "${createCall.model}" inside try/catch fails to recover cleanly from P2002 unique conflicts.`
  const ce = safe ? undefined : `Catch block after "${subject}" does not reliably handle P2002 or discards its recovery lookup before rethrowing.`
  pushOb(
    ctx,
    { ruleId: "prisma/find-then-create-race", subject, safe, createMode: mode, raceIr, message: msg, ...(ce !== undefined ? { counterexample: ce } : {}) },
    createCall.node
  )
}

/** Emit a safe `prisma/find-then-create-race` obligation for an atomic Prisma `upsert()` call. */
export const emitUpsertSafe = async (ctx: ExtractCtx, pCall: PrismaCall): Promise<void> => {
  if (pCall.method !== "upsert" || hasIgnoreComment(ctx, pCall.node)) return
  const tx = await enclosingTxInfo(ctx, pCall.node)
  const raceIr: PrismaRaceIr = {
    model: pCall.model,
    findMethod: "upsert",
    findWhereKeys: extractCallSubKeys(ctx, pCall.node, "where"),
    createDataKeys: extractCallSubKeys(ctx, pCall.node, "create"),
    isUpsert: true,
    inTransaction: tx.inTransaction,
    txIsolation: tx.txIsolation,
    findUsesTxClient: tx.cbParam !== undefined && pCall.clientText === tx.cbParam,
    createUsesTxClient: tx.cbParam !== undefined && pCall.clientText === tx.cbParam,
    guardChecksAbsent: true,
    catchInfo: await extractEnclosingCatchIr(ctx, pCall.node),
    plan: await extractRacePlan(ctx, pCall),
  }
  const msg = `Atomic upsert on "${pCall.model}" avoids find-then-create race.`
  pushOb(
    ctx,
    { ruleId: "prisma/find-then-create-race", subject: `${pCall.clientText}.${pCall.model}.upsert`, safe: true, createMode: "AtomicUpsert", raceIr, message: msg },
    pCall.node
  )
}
