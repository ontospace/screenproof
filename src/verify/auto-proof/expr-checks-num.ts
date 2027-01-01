// Numeric, overflow, NaN, and array-allocation safety checks for auto-proof rule 5.
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import type { SafetyCheckCtx } from "./expr-checks"
import { MAX_ARRAY_LENGTH, TYPED_ARRAY_NAMES } from "./mutations"
import type { PathState } from "./path-state"
import { buildSmtQuery, createSmtEnv, evalConstExpr, exprToSmt, getGuaranteedNanReason, isPureSmt, runAutoProofSmt, symKey, toSmtSym } from "./smt-encode"
import { MAX_SAFE_INT, MIN_SAFE_INT, type AutoProofRuleId } from "./types"

export interface NumCheckReport {
  readonly addFinding: (
    ctx: SafetyCheckCtx,
    code: AutoProofRuleId,
    node: TsNode,
    message: string,
    remediation: string,
    ce?: string,
    level?: "smt-proved" | "static-ir-proved"
  ) => void
  readonly addProved: (ctx: SafetyCheckCtx, code: AutoProofRuleId, node: TsNode, prop: string, detail: string, level?: "smt-proved" | "static-ir-proved") => void
}

const checkFloatLiteralEq = (ctx: SafetyCheckCtx, u: import("typescript").BinaryExpression, state: PathState, report: NumCheckReport): void => {
  const { ts, sf } = ctx
  const op = u.operatorToken.kind
  if (
    op !== ts.SyntaxKind.EqualsEqualsEqualsToken &&
    op !== ts.SyntaxKind.EqualsEqualsToken &&
    op !== ts.SyntaxKind.ExclamationEqualsEqualsToken &&
    op !== ts.SyntaxKind.ExclamationEqualsToken
  ) {
    return
  }
  const hasFloatLit = (n: TsExpression): boolean => {
    const e = unwrapExpr(ts, n)
    if (ts.isNumericLiteral(e)) return e.text.includes(".") || /e-/i.test(e.text)
    if (ts.isBinaryExpression(e)) return hasFloatLit(e.left) || hasFloatLit(e.right)
    if (ts.isPrefixUnaryExpression(e)) return hasFloatLit(e.operand)
    return false
  }
  const evalExactScaled = (n: TsExpression): { readonly num: bigint; readonly scale: number } | undefined => {
    const e = unwrapExpr(ts, n)
    if (ts.isNumericLiteral(e)) {
      const t = e.text.replaceAll("_", "")
      if (!/^\d+(?:\.\d+)?$/.test(t)) return undefined
      const dot = t.indexOf(".")
      if (dot < 0) return { num: BigInt(t), scale: 0 }
      return { num: BigInt(t.slice(0, dot) + t.slice(dot + 1)), scale: t.length - dot - 1 }
    }
    if (ts.isBinaryExpression(e) && (e.operatorToken.kind === ts.SyntaxKind.PlusToken || e.operatorToken.kind === ts.SyntaxKind.MinusToken)) {
      const l = evalExactScaled(e.left)
      const r = evalExactScaled(e.right)
      if (l === undefined || r === undefined) return undefined
      const s = Math.max(l.scale, r.scale)
      const ln = l.num * 10n ** BigInt(s - l.scale)
      const rn = r.num * 10n ** BigInt(s - r.scale)
      return { num: e.operatorToken.kind === ts.SyntaxKind.PlusToken ? ln + rn : ln - rn, scale: s }
    }
    return undefined
  }
  if (!hasFloatLit(u.left) && !hasFloatLit(u.right)) return
  const lv = evalConstExpr(ts, u.left, state.consts, ctx.summaries)
  const rv = evalConstExpr(ts, u.right, state.consts, ctx.summaries)
  const le = evalExactScaled(u.left)
  const re = evalExactScaled(u.right)
  if (typeof lv === "number" && typeof rv === "number" && le !== undefined && re !== undefined) {
    const s = Math.max(le.scale, re.scale)
    const exactEq = le.num * 10n ** BigInt(s - le.scale) === re.num * 10n ** BigInt(s - re.scale)
    const floatEq = lv === rv
    if (exactEq !== floatEq) {
      report.addFinding(
        ctx,
        "ts/integer-overflow-nan",
        u,
        `Floating-point rounding mismatch in \`${u.getText(sf)}\`: IEEE-754 yields ${lv} vs ${rv} (exact decimal equality is ${exactEq}).`,
        "Use integer minor units or compare with an epsilon tolerance.",
        `${lv} !== ${rv}`
      )
    }
  }
}

const checkNanReflexivity = (ctx: SafetyCheckCtx, u: import("typescript").BinaryExpression, state: PathState, report: NumCheckReport): void => {
  const { ts, sf } = ctx
  if (u.operatorToken.kind !== ts.SyntaxKind.EqualsEqualsEqualsToken && u.operatorToken.kind !== ts.SyntaxKind.EqualsEqualsToken) return
  const lk = symKey(ts, u.left)
  const rk = symKey(ts, u.right)
  if (lk === undefined || lk !== rk) return
  const smt = toSmtSym(lk)
  const sort = state.smtTypes.get(smt)
  if (sort === "Bool" || state.knownCollections.has(lk)) return
  if (typeof state.consts.get(lk) === "string" || typeof state.consts.get(lk) === "boolean") return
  if (state.consts.has(lk) && typeof state.consts.get(lk) === "number" && !Number.isNaN(state.consts.get(lk) as number)) return
  report.addFinding(
    ctx,
    "ts/integer-overflow-nan",
    u,
    `Self-equality \`${u.getText(sf)}\` is false when \`${lk}\` is NaN.`,
    `Use \`Number.isNaN(${lk})\` explicitly if testing for NaN.`
  )
}

const checkArrayAlloc = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState, report: NumCheckReport): Promise<void> => {
  const { ts, sf } = ctx
  const isNew = ts.isNewExpression(u) && ts.isIdentifier(u.expression) && TYPED_ARRAY_NAMES.has(u.expression.text) && u.arguments?.length === 1
  const isCall = ts.isCallExpression(u) && ts.isIdentifier(u.expression) && u.expression.text === "Array" && u.arguments.length === 1
  if (!isNew && !isCall) return
  const ctorName = (u.expression as import("typescript").Identifier).text
  const arg = u.arguments?.[0]
  if (arg === undefined) return
  const c = evalConstExpr(ts, arg, state.consts, ctx.summaries)
  if (typeof c === "number" && (c < 0 || !Number.isInteger(c) || c > MAX_ARRAY_LENGTH)) {
    report.addFinding(
      ctx,
      "ts/integer-overflow-nan",
      u,
      `\`${isNew ? "new " : ""}${ctorName}(${c})\` throws RangeError for invalid array length.`,
      "Validate length is an integer in [0, 2^32 - 1] before allocating.",
      `length = ${c}`
    )
    return
  }
  if (state.smtConds.length > 0 && isPureSmt(ts, arg)) {
    const env = createSmtEnv(state.knownCollections, state.smtTypes)
    const aSmt = exprToSmt(ts, arg, env)
    if (aSmt !== undefined && [...env.vars].some((v) => state.smtVars.has(v))) {
      const res = await runAutoProofSmt(
        ctx,
        "ts/integer-overflow-nan",
        buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(< ${aSmt} 0)`, env }, state.smtTypes),
        new Map([...state.smtVars, ...env.rev])
      )
      if (res.status === "sat") {
        report.addFinding(
          ctx,
          "ts/integer-overflow-nan",
          u,
          `\`${isNew ? "new " : ""}${ctorName}(${arg.getText(sf)})\` can receive a negative length on this path.`,
          "Guard `length >= 0` before allocating.",
          res.humanCe,
          "smt-proved"
        )
      } else if (res.status === "unsat") {
        report.addProved(ctx, "ts/integer-overflow-nan", u, `${ctorName}(${arg.getText(sf)}) >= 0`, "Z3 QF_LIA proved allocation length is non-negative.")
      }
    }
  }
}

/** Check numeric overflow, NaN propagation, float equality, NaN reflexivity, and array allocation bounds. */
export const checkOverflowAndNan = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState, report: NumCheckReport): Promise<void> => {
  const { ts, sf } = ctx
  if (!ctx.enabled.has("ts/integer-overflow-nan")) return
  const nanR = getGuaranteedNanReason(ts, u, state.consts, ctx.summaries)
  if (nanR !== undefined) report.addFinding(ctx, "ts/integer-overflow-nan", u, nanR, "Validate numeric inputs and avoid 0/0, NaN, or invalid Math domains.")
  if (ts.isBinaryExpression(u)) {
    checkFloatLiteralEq(ctx, u, state, report)
    checkNanReflexivity(ctx, u, state, report)
    if ([ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.AsteriskAsteriskToken].includes(u.operatorToken.kind)) {
      const val = evalConstExpr(ts, u, state.consts, ctx.summaries)
      if (typeof val === "number" && Number.isFinite(val) && (val > MAX_SAFE_INT || val < MIN_SAFE_INT)) {
        report.addFinding(
          ctx,
          "ts/integer-overflow-nan",
          u,
          `Integer expression \`${u.getText(sf)}\` exceeds safe integer range (|x| > ${MAX_SAFE_INT}).`,
          "Use BigInt or clamp within safe integer bounds.",
          `result = ${val}`
        )
      }
    }
  } else if (ts.isCallExpression(u) && u.expression.getText() === "Math.pow" && u.arguments.length === 2) {
    const val = evalConstExpr(ts, u, state.consts, ctx.summaries)
    if (typeof val === "number" && Number.isFinite(val) && (val > MAX_SAFE_INT || val < MIN_SAFE_INT)) {
      report.addFinding(
        ctx,
        "ts/integer-overflow-nan",
        u,
        `Integer expression \`${u.getText(sf)}\` exceeds safe integer range (|x| > ${MAX_SAFE_INT}).`,
        "Use BigInt or clamp within safe integer bounds.",
        `result = ${val}`
      )
    }
  }
  await checkArrayAlloc(ctx, u, state, report)
}
