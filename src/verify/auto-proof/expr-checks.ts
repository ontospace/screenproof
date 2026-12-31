// Per-expression AST + Z3 QF_LIA safety checks for rules 1, 2, 3, 5, and 6.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { VcCache } from "../cache"
import { applyGuard, cloneState, type PathState } from "./path-state"
import { buildSmtQuery, evalConstExpr, exprToSmt, getGuaranteedNanReason, isPredFormula, isPureSmt, isZeroVal, runAutoProofSmt, symKey, toSmtSym, type SmtEnv } from "./smt-encode"
import { MAX_SAFE_INT, MIN_SAFE_INT, type AutoProofRuleId, type FunctionSummary } from "./types"

export interface SafetyCheckCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly filePath: string
  readonly enabled: ReadonlySet<string>
  readonly skipSmt: boolean
  readonly smtTimeoutMs: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly summaries: ReadonlyMap<string, FunctionSummary>
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
  readonly reportedKeys: Set<string>
}

const locOf = (sf: TsSourceFile, node: TsNode) => {
  const lc = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  return { line: lc.line + 1, column: lc.character + 1 }
}

export const addSafetyFinding = (
  ctx: SafetyCheckCtx,
  code: AutoProofRuleId,
  node: TsNode,
  message: string,
  remediation: string,
  ce?: string,
  level: "smt-proved" | "static-ir-proved" = "static-ir-proved"
): void => {
  if (!ctx.enabled.has(code)) return
  const { line, column } = locOf(ctx.sf, node)
  const key = `${code}:${ctx.filePath}:${line}:${column}:${message}`
  if (ctx.reportedKeys.has(key)) return
  ctx.reportedKeys.add(key)
  ctx.coveredRuleIds.add(code)
  ctx.findings.push({
    severity: "error",
    code,
    location: `${ctx.filePath}:${line}`,
    column,
    message,
    remediation,
    level,
    ...(ce !== undefined ? { counterexample: ce } : {}),
  })
}

const addProved = (ctx: SafetyCheckCtx, code: AutoProofRuleId, node: TsNode, prop: string, detail: string, level: "smt-proved" | "static-ir-proved" = "smt-proved"): void => {
  if (!ctx.enabled.has(code)) return
  ctx.coveredRuleIds.add(code)
  ctx.proved.push({ subject: `${ctx.filePath}:${locOf(ctx.sf, node).line}`, property: `${code}: ${prop}`, level, detail })
}

const checkOverflowAndNan = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (!ctx.enabled.has("ts/integer-overflow-nan")) return
  const nanR = getGuaranteedNanReason(ts, u, state.consts, ctx.summaries)
  if (nanR !== undefined) addSafetyFinding(ctx, "ts/integer-overflow-nan", u, nanR, "Validate numeric inputs and avoid 0/0, NaN, or invalid Math domains.")
  if (
    ts.isBinaryExpression(u) &&
    [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.AsteriskAsteriskToken].includes(u.operatorToken.kind)
  ) {
    const val = evalConstExpr(ts, u, state.consts, ctx.summaries)
    if (typeof val === "number" && Number.isFinite(val) && (val > MAX_SAFE_INT || val < MIN_SAFE_INT)) {
      addSafetyFinding(
        ctx,
        "ts/integer-overflow-nan",
        u,
        `Integer expression \`${u.getText(sf)}\` exceeds safe integer range (|x| > ${MAX_SAFE_INT}).`,
        "Use BigInt or clamp within safe integer bounds.",
        `result = ${val}`
      )
    }
  }
  if (ts.isNewExpression(u) && ts.isIdentifier(u.expression) && u.expression.text === "Array" && u.arguments?.length === 1) {
    const arg = u.arguments[0]!
    const c = evalConstExpr(ts, arg, state.consts, ctx.summaries)
    if (typeof c === "number" && (c < 0 || !Number.isInteger(c))) {
      addSafetyFinding(
        ctx,
        "ts/integer-overflow-nan",
        u,
        `\`new Array(${c})\` throws RangeError for negative or non-integer length.`,
        "Validate non-negative integer length before allocating.",
        `length = ${c}`
      )
    } else if (state.smtConds.length > 0 && isPureSmt(ts, arg)) {
      const env: SmtEnv = { vars: new Set(), rev: new Map(), lengths: new Set() }
      const aSmt = exprToSmt(ts, arg, env)
      if (aSmt !== undefined && [...env.vars].some((v) => state.smtVars.has(v))) {
        const res = await runAutoProofSmt(
          ctx,
          "ts/integer-overflow-nan",
          buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(< ${aSmt} 0)`, env }),
          new Map([...state.smtVars, ...env.rev])
        )
        if (res.status === "sat") {
          addSafetyFinding(
            ctx,
            "ts/integer-overflow-nan",
            u,
            `\`new Array(${arg.getText(sf)})\` can receive a negative length on this path.`,
            "Guard `length >= 0` before allocating.",
            res.humanCe,
            "smt-proved"
          )
        } else if (res.status === "unsat") {
          addProved(ctx, "ts/integer-overflow-nan", u, `new Array(${arg.getText(sf)}) >= 0`, "Z3 QF_LIA proved allocation length is non-negative.")
        }
      }
    }
  }
}

const checkDivByZero = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (
    !ctx.enabled.has("ts/div-by-zero") ||
    !ts.isBinaryExpression(u) ||
    ![ts.SyntaxKind.SlashToken, ts.SyntaxKind.PercentToken, ts.SyntaxKind.SlashEqualsToken, ts.SyntaxKind.PercentEqualsToken].includes(u.operatorToken.kind)
  ) {
    return
  }
  const lC = evalConstExpr(ts, u.left, state.consts, ctx.summaries)
  const rC = evalConstExpr(ts, u.right, state.consts, ctx.summaries)
  const rK = symKey(ts, u.right)
  if (isZeroVal(lC) && isZeroVal(rC)) return
  if (isZeroVal(rC)) {
    addSafetyFinding(
      ctx,
      "ts/div-by-zero",
      u,
      `Division or modulo by zero in \`${u.getText(sf)}\`.`,
      "Ensure the divisor is non-zero before dividing.",
      `${u.right.getText(sf)} = 0`
    )
  } else if (rK !== undefined && state.nonZero.has(rK)) {
    addProved(ctx, "ts/div-by-zero", u, `${rK} !== 0`, "Dominating guard guarantees non-zero divisor.", "static-ir-proved")
  } else if (rK !== undefined && state.maybeZero.has(rK)) {
    const env: SmtEnv = { vars: new Set(), rev: new Map(), lengths: new Set() }
    const rSmt = exprToSmt(ts, u.right, env)
    if (rSmt !== undefined && state.smtConds.length > 0) {
      const res = await runAutoProofSmt(
        ctx,
        "ts/div-by-zero",
        buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(= ${rSmt} 0)`, env }),
        new Map([...state.smtVars, ...env.rev])
      )
      if (res.status === "sat") {
        addSafetyFinding(
          ctx,
          "ts/div-by-zero",
          u,
          `Divisor \`${rK}\` can be 0 on this path in \`${u.getText(sf)}\`.`,
          `Guard \`if (${rK} === 0)\` (or use \`${rK} > 0\`) before dividing.`,
          res.humanCe ?? `${rK} = 0`,
          "smt-proved"
        )
      } else if (res.status === "unsat") {
        addProved(ctx, "ts/div-by-zero", u, `${rK} !== 0`, "Z3 QF_LIA proved divisor cannot be zero.")
      }
    } else {
      addSafetyFinding(ctx, "ts/div-by-zero", u, `Divisor \`${rK}\` can be 0 on this path in \`${u.getText(sf)}\`.`, `Guard \`if (${rK} === 0)\` before dividing.`, `${rK} = 0`)
    }
  }
}

const checkBounds = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (!ctx.enabled.has("ts/bounds-out-of-range")) return
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && u.expression.name.text === "slice" && u.arguments.length === 2) {
    const s = evalConstExpr(ts, u.arguments[0]!, state.consts, ctx.summaries)
    const e = evalConstExpr(ts, u.arguments[1]!, state.consts, ctx.summaries)
    if (typeof s === "number" && typeof e === "number" && s >= 0 && e >= 0 && s > e) {
      addSafetyFinding(
        ctx,
        "ts/bounds-out-of-range",
        u,
        `Inverted slice range \`${u.getText(sf)}\` (${s} > ${e}) always returns empty.`,
        "Swap start and end arguments or verify range bounds.",
        `start = ${s}, end = ${e}`
      )
    }
  }
  if (!ts.isElementAccessExpression(u) || u.argumentExpression === undefined) return
  const tK = symKey(ts, u.expression)
  const iC = evalConstExpr(ts, u.argumentExpression, state.consts, ctx.summaries)
  const iK = symKey(ts, u.argumentExpression)
  const lK = tK !== undefined ? `${tK}.length` : undefined
  if (typeof iC === "number" && Number.isFinite(iC)) {
    if (iC < 0) addSafetyFinding(ctx, "ts/bounds-out-of-range", u, `Negative index \`${iC}\` in \`${u.getText(sf)}\`.`, "Use a non-negative index or `.at(...)`.", `index = ${iC}`)
    else if (tK !== undefined && state.arrayLengths.has(tK) && iC >= state.arrayLengths.get(tK)!) {
      addSafetyFinding(
        ctx,
        "ts/bounds-out-of-range",
        u,
        `Index \`${iC}\` is out of bounds for \`${tK}\` (length ${state.arrayLengths.get(tK)!}).`,
        `Keep index in [0, ${state.arrayLengths.get(tK)!}).`,
        `index = ${iC}, ${tK}.length = ${state.arrayLengths.get(tK)!}`
      )
    } else if (iC === 0 && tK !== undefined && state.possiblyEmpty.has(tK) && !state.nonEmpty.has(tK)) {
      addSafetyFinding(ctx, "ts/bounds-out-of-range", u, `Indexing \`${tK}[0]\` on a possibly empty array.`, `Return early or guard \`if (${tK}.length > 0)\`.`, `${tK}.length = 0`)
    }
  } else if (iK !== undefined && lK !== undefined && iK === lK) {
    addSafetyFinding(
      ctx,
      "ts/bounds-out-of-range",
      u,
      `Off-by-one access \`${u.getText(sf)}\`: index equals array length.`,
      `Use \`${tK}[${tK}.length - 1]\` after checking \`${tK}.length > 0\`.`,
      `${iK} = ${lK}`
    )
  } else if (iK !== undefined && lK !== undefined) {
    if (state.ltBounds.get(iK)?.has(lK)) {
      addProved(ctx, "ts/bounds-out-of-range", u, `${iK} < ${lK}`, "Loop/branch invariant proves index is within bounds.", "static-ir-proved")
    } else if (state.leBounds.get(iK)?.has(lK)) {
      const env: SmtEnv = { vars: new Set(), rev: new Map(), lengths: new Set() }
      const iSmt = exprToSmt(ts, u.argumentExpression, env)
      const lSmt = toSmtSym(lK)
      env.vars.add(lSmt)
      env.rev.set(lSmt, lK)
      env.lengths.add(lSmt)
      if (iSmt !== undefined && state.smtConds.length > 0) {
        const res = await runAutoProofSmt(
          ctx,
          "ts/bounds-out-of-range",
          buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(or (< ${iSmt} 0) (>= ${iSmt} ${lSmt}))`, env }),
          new Map([...state.smtVars, ...env.rev])
        )
        if (res.status === "sat") {
          addSafetyFinding(
            ctx,
            "ts/bounds-out-of-range",
            u,
            `Index \`${iK}\` can reach \`${lK}\` (off-by-one) in \`${u.getText(sf)}\`.`,
            `Change \`${iK} <= ${lK}\` to \`${iK} < ${lK}\`.`,
            res.humanCe,
            "smt-proved"
          )
        } else if (res.status === "unsat") addProved(ctx, "ts/bounds-out-of-range", u, `0 <= ${iK} < ${lK}`, "Z3 QF_LIA proved index is in bounds.")
      } else {
        addSafetyFinding(
          ctx,
          "ts/bounds-out-of-range",
          u,
          `Index \`${iK}\` can reach \`${lK}\` (off-by-one) in \`${u.getText(sf)}\`.`,
          `Change \`${iK} <= ${lK}\` to \`${iK} < ${lK}\`.`,
          `${iK} = ${lK}`
        )
      }
    }
  }
}

const checkNonNull = (ctx: SafetyCheckCtx, expr: TsExpression, state: PathState): void => {
  const { ts, sf } = ctx
  if (!ctx.enabled.has("ts/unsafe-non-null-assertion") || !ts.isNonNullExpression(expr)) return
  const inner = unwrapExpr(ts, expr.expression)
  const innerKey = symKey(ts, inner)
  if (ts.isCallExpression(inner) && ts.isPropertyAccessExpression(inner.expression)) {
    const m = inner.expression.name.text
    const recvKey = symKey(ts, inner.expression.expression)
    if (m === "get" && inner.arguments.length === 1 && recvKey !== undefined && !state.hasKeys.has(`${recvKey}::${inner.arguments[0]!.getText()}`)) {
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion on \`${inner.getText(sf)}\` without dominating \`${recvKey}.has(...)\` check.`,
        `Check \`if (${recvKey}.has(key))\` or handle \`undefined\`.`
      )
    } else if (m === "find" || m === "findLast") {
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion on \`${inner.getText(sf)}\` which may return undefined.`,
        "Check `!== undefined` instead of using `!`."
      )
    } else if ((m === "pop" || m === "shift") && recvKey !== undefined && !state.nonEmpty.has(recvKey)) {
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion on \`${inner.getText(sf)}\` without dominating \`${recvKey}.length > 0\` check.`,
        `Guard with \`if (${recvKey}.length > 0)\` or \`while (${recvKey}.length > 0)\`.`
      )
    }
  } else if (ts.isElementAccessExpression(inner) && inner.argumentExpression !== undefined) {
    const arrExpr = unwrapExpr(ts, inner.expression)
    const idxC = evalConstExpr(ts, inner.argumentExpression, state.consts, ctx.summaries)
    if (ts.isIdentifier(arrExpr) && idxC === 0) {
      const arrK = arrExpr.text
      const isOk =
        state.nonEmpty.has(arrK) ||
        (state.minLengths.get(arrK) ?? 0) > 0 ||
        (state.regexMatches.has(arrK) && state.nonNull.has(arrK)) ||
        (state.nonNull.has(arrK) && state.nonZero.has(arrK))
      if (!isOk) {
        addSafetyFinding(
          ctx,
          "ts/unsafe-non-null-assertion",
          expr,
          `Unsafe non-null assertion on element access \`${inner.getText(sf)}\` without dominating bounds check.`,
          "Verify index is within array bounds before asserting non-null."
        )
      }
    }
  } else if (innerKey !== undefined && !state.nonNull.has(innerKey) && (state.nullMaybe.has(innerKey) || state.undefMaybe.has(innerKey))) {
    const kind = state.nullMaybe.has(innerKey) && state.undefMaybe.has(innerKey) ? "null or undefined" : state.nullMaybe.has(innerKey) ? "null" : "undefined"
    addSafetyFinding(
      ctx,
      "ts/unsafe-non-null-assertion",
      expr,
      `Unsafe non-null assertion \`${innerKey}!\` when \`${innerKey}\` may still be ${kind}.`,
      `Narrow \`${innerKey}\` with \`if (${innerKey} != null)\` before use.`
    )
  }
}

const checkAssertCall = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (
    !ctx.enabled.has("ts/unreachable-or-assertion-fail") ||
    !ts.isCallExpression(u) ||
    u.arguments.length < 1 ||
    !/^(?:assert|invariant|console\.assert)$/.test(u.expression.getText())
  ) {
    return
  }
  const cond = u.arguments[0]!
  const cv = evalConstExpr(ts, cond, state.consts, ctx.summaries)
  if (cv === false || cv === 0 || cv === "") {
    addSafetyFinding(ctx, "ts/unreachable-or-assertion-fail", u, `Assertion \`${u.getText(sf)}\` always fails.`, "Fix the failing invariant or remove the unreachable assertion.")
  } else if (state.smtConds.length > 0 && isPureSmt(ts, cond)) {
    const env: SmtEnv = { vars: new Set(), rev: new Map(), lengths: new Set() }
    const f = exprToSmt(ts, cond, env)
    if (isPredFormula(f)) {
      const res = await runAutoProofSmt(
        ctx,
        "ts/unreachable-or-assertion-fail",
        buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f, env }),
        new Map([...state.smtVars, ...env.rev])
      )
      if (res.status === "unsat") {
        addSafetyFinding(
          ctx,
          "ts/unreachable-or-assertion-fail",
          u,
          `Assertion \`${cond.getText(sf)}\` is contradicted by the enclosing path conditions.`,
          "Strengthen the guard or fix the logic before this assertion.",
          undefined,
          "smt-proved"
        )
      }
    }
  }
}

/** Check a single expression (and its sub-expressions) against rules 1, 2, 3, 5, and 6. */
export const checkSafetyExpr = async (ctx: SafetyCheckCtx, expr: TsExpression, state: PathState): Promise<void> => {
  const { ts } = ctx
  if (ctx.signal?.aborted || state.unreachable) return
  const u = unwrapExpr(ts, expr)
  await checkOverflowAndNan(ctx, u, state)
  await checkDivByZero(ctx, u, state)
  await checkBounds(ctx, u, state)
  checkNonNull(ctx, expr, state)
  await checkAssertCall(ctx, u, state)
  if (ts.isFunctionLike(u)) return
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
    await checkSafetyExpr(ctx, u.left, state)
    const rhsState = cloneState(state)
    applyGuard(ts, u.left, rhsState, false)
    await checkSafetyExpr(ctx, u.right, rhsState)
    return
  }
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    await checkSafetyExpr(ctx, u.left, state)
    const rhsState = cloneState(state)
    applyGuard(ts, u.left, rhsState, true)
    await checkSafetyExpr(ctx, u.right, rhsState)
    return
  }
  if (ts.isConditionalExpression(u)) {
    await checkSafetyExpr(ctx, u.condition, state)
    const tState = cloneState(state)
    applyGuard(ts, u.condition, tState, true)
    await checkSafetyExpr(ctx, u.whenTrue, tState)
    const fState = cloneState(state)
    applyGuard(ts, u.condition, fState, false)
    await checkSafetyExpr(ctx, u.whenFalse, fState)
    return
  }
  const kids: TsExpression[] = []
  ts.forEachChild(u, (c) => {
    if (ts.isExpression(c)) kids.push(c)
  })
  for (const k of kids) await checkSafetyExpr(ctx, k, state)
}
