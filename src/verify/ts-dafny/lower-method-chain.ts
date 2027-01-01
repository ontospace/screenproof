import type { TsExpression } from "../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { optionalReceiver, projectAccess } from "./projection"
import type { IrExpr } from "./types"

type Call = import("typescript").CallExpression
type Member = import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression
type Step = { access: Member; call?: Call }

/** A chain ends at parentheses, not at the first nonoptional call. For
 * x?.a.b() skip b() when x is nullish, but still require a on the taken
 * branch. A built-in method itself exists once its receiver is valid. */
export const lowerMethodChain = (
  expression: TsExpression,
  ctx: ExprLowerCtx,
  lower: (node: TsExpression, ctx: ExprLowerCtx) => IrExpr,
  invoke: (node: Call, obj: TsExpression, method: string, target: IrExpr, ctx: ExprLowerCtx) => IrExpr
): IrExpr | undefined => {
  const { ts } = ctx
  const steps: Step[] = []
  let base = expression
  while (ts.isOptionalChain(base)) {
    if (ts.isNonNullExpression(base)) {
      base = base.expression
      continue
    }
    const call = ts.isCallExpression(base) ? base : undefined
    const access = call?.expression ?? base
    if (!ts.isPropertyAccessExpression(access) && !ts.isElementAccessExpression(access)) return
    if (call && (ctx.resolveIntrinsic?.(access) || ctx.resolveValue?.(access)?.kind === "function")) return
    if (call && ts.isElementAccessExpression(access) && !ts.isStringLiteralLike(access.argumentExpression)) return
    steps.push({ access, ...(call ? { call } : {}) })
    base = access.expression
  }
  if (!steps.some(({ call }) => call)) return

  const visit = (index: number, value: IrExpr, scope: ExprLowerCtx): IrExpr => {
    const step = steps[index]
    if (!step) return value
    const { access, call } = step
    const use = (target: IrExpr, inner: ExprLowerCtx) => {
      const key = ts.isPropertyAccessExpression(access) ? access.name.text : access.argumentExpression
      const next = call
        ? invoke(call, access.expression, typeof key === "string" ? key : (key as import("typescript").StringLiteralLike).text, target, inner)
        : projectAccess(target, typeof key === "string" ? key : lower(key, inner), false, inner)
      return visit(index - 1, next, inner)
    }
    return access.questionDotToken ? optionalReceiver(value, scope, use) : use(value, scope)
  }
  return visit(steps.length - 1, lower(base, { ...ctx, expectedType: undefined }), ctx)
}
