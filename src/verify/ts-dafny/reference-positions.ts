import type { ExprLowerCtx } from "./lower-expr"
import { lowerUtf16Position } from "./lower-utf16"
import type { IrExpr } from "./types"

const ARRAY_POSITION_LIMIT = 2 ** 32

const literalNumber = (expr: IrExpr): number | undefined => {
  if ((expr.kind === "int" && expr.raw === undefined) || expr.kind === "real") return expr.value
  if (expr.kind === "null") return 0
  if (expr.kind === "bool" || expr.kind === "string") return Number(expr.value)
  if (expr.kind === "unop" && expr.op === "-") {
    const inner = literalNumber(expr.expr)
    if (inner !== undefined) return -inner
  }
  return undefined
}

/** ToIntegerOrInfinity followed by saturation outside the range of JS arrays.
 * Nonconstant Number operands use the existing safe-integer flow certificate. */
export const lowerArrayPosition = (value: IrExpr, target: IrExpr, ctx?: ExprLowerCtx): IrExpr | undefined => {
  const numeric = literalNumber(value)
  if (numeric !== undefined) {
    const truncated = Number.isNaN(numeric) ? 0 : Math.trunc(numeric)
    return { kind: "int", value: Math.max(-ARRAY_POSITION_LIMIT, Math.min(ARRAY_POSITION_LIMIT, truncated)) }
  }
  return ctx ? lowerUtf16Position(value, target, ctx) : undefined
}
