import type { TsExpression } from "../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { optionalReceiver, projectAccess } from "./projection"
import type { IrExpr } from "./types"

type Call = import("../../lang/ts").CallExpression
type Member = import("../../lang/ts").PropertyAccessExpression | import("../../lang/ts").ElementAccessExpression
type Step = { access: Member; call?: Call }

/** A chain ends at parentheses, not at the first nonoptional call. For
 * x?.a.b() skip b() when x is nullish, but still require a on the taken
 * branch. A built-in method itself exists once its receiver is valid. */
export const lowerMethodChain = async (
  expression: TsExpression,
  ctx: ExprLowerCtx,
  lower: (node: TsExpression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>,
  invoke: (node: Call, obj: TsExpression, method: string, target: IrExpr, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrExpr | undefined> => {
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
    if (call && ((await ctx.resolveIntrinsic?.(access)) || (await ctx.resolveValue?.(access))?.kind === "function")) return
    if (call && ts.isElementAccessExpression(access) && !ts.isStringLiteralLike(access.argumentExpression)) return
    steps.push({ access, ...(call ? { call } : {}) })
    base = access.expression
  }
  if (!steps.some(({ call }) => call)) return

  const visit = async (index: number, value: IrExpr, scope: ExprLowerCtx): Promise<IrExpr> => {
    const step = steps[index]
    if (!step) return value
    const { access, call } = step
    const use = async (target: IrExpr, inner: ExprLowerCtx) => {
      const key = ts.isPropertyAccessExpression(access) ? access.name.text : access.argumentExpression
      const next = call
        ? await invoke(call, access.expression, typeof key === "string" ? key : (key as import("../../lang/ts").StringLiteralLike).text, target, inner)
        : await projectAccess(target, typeof key === "string" ? key : await lower(key, inner), false, inner)
      return await visit(index - 1, next, inner)
    }
    return access.questionDotToken ? await optionalReceiver(value, scope, use) : await use(value, scope)
  }
  return await visit(steps.length - 1, await lower(base, { ...ctx, expectedType: undefined }), ctx)
}
