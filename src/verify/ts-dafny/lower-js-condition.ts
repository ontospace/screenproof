import { payloadTruth } from "./lower-js-value"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { instDecl } from "./lower-type-shapes"
import { resolveTypeAlias } from "./lower-types"
import { isUtf16Number, lowerUtf16Condition } from "./lower-utf16"
import { evaluateSourceOnce, observeOption } from "./source-evaluation"
import type { IrExpr, IrType } from "./types"

const truth = (value: boolean): IrExpr => ({ kind: "bool", value })
const zero = (bigint: boolean): IrExpr => ({ kind: "int", value: 0, ...(bigint ? { raw: "0" } : {}) })
const nonzero = (value: IrExpr, bigint: boolean): IrExpr => ({ kind: "binop", op: "!=", left: value, right: zero(bigint) })
const and = (left: IrExpr, right: IrExpr): IrExpr => ({ kind: "binop", op: "&&", left, right })

/** Lower ToBoolean only at a JavaScript condition. Logical expressions in
 * value position can return an operand and must keep that value. */
export const lowerJsCondition = async (value: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr> => {
  if (value.kind === "binop" && (value.op === "&&" || value.op === "||")) {
    return { ...value, left: await lowerJsCondition(value.left, ctx), right: await lowerJsCondition(value.right, ctx) }
  }
  if (value.kind === "null") return truth(false)
  if (value.kind === "int" || value.kind === "real") return truth(Boolean(value.kind === "int" && value.raw !== undefined ? BigInt(value.raw) : value.value))
  if (value.kind === "string") return truth(value.value.length !== 0)
  if (isUtf16Number(value, ctx)) return lowerUtf16Condition(value, ctx)
  const convert = async (current: IrExpr, irType: IrType): Promise<IrExpr> => {
    const type = resolveTypeAlias(irType, ctx.typeDecls)
    const present = (v: IrExpr): IrExpr => ({ kind: "isVariant", target: observeOption(v, type, ctx), ctorName: "Some" })
    const observed = async (result: boolean): Promise<IrExpr> => await evaluateSourceOnce(current, ctx, "spBool", async () => truth(result), type)
    const dynamic = payloadTruth(current, type, ctx)
    if (dynamic) return dynamic
    if (type.kind === "option") {
      const check = async (input: IrExpr): Promise<IrExpr> => {
        ctx.usePrelude("OptionIsSome")
        const present: IrExpr = { kind: "call", name: "OptionIsSome", args: [input] }
        const payload: IrExpr = { kind: "field", target: input, field: "value", unwrapOption: true }
        return and(present, await convert(payload, type.inner))
      }
      if (current.kind === "var" || (current.kind === "field" && current.target.kind === "var")) return await check(current)
      const name = ctx.freshTemp?.("spBool") ?? "spBool_1"
      return { kind: "let", name, value: current, body: await check({ kind: "var", name }) }
    }
    if (type.kind === "literal") return type.value ? present(current) : await observed(false)
    if (type.kind === "prim") {
      if (type.runtime === "bigint") return await evaluateSourceOnce(current, ctx, "spBool", async (v) => and(present(v), nonzero(v, true)), type)
      if (type.name === "string")
        return await evaluateSourceOnce(current, ctx, "spBool", async (v) => and(present(v), { kind: "binop", op: "!=", left: v, right: { kind: "string", value: "" } }), type)
      if (type.name === "unit") return await observed(false)
      if (type.name === "int" || type.name === "real" || type.name === "nat") {
        ctx.usePrelude("IsNaN")
        return await evaluateSourceOnce(
          current,
          ctx,
          "spBool",
          async (observed) =>
            and(
              present(observed),
              and(nonzero(observed, false), {
                kind: "unop",
                op: "!",
                expr: { kind: "call", name: "IsNaN", args: [observed], numberTruthiness: true },
              })
            ),
          type
        )
      }
      return current
    }
    const decl = instDecl(type, ctx.typeDecls)
    if (
      type.kind === "seq" ||
      type.kind === "tuple" ||
      type.kind === "map" ||
      type.kind === "set" ||
      decl?.kind === "record" ||
      (decl?.kind === "datatype" && decl.tagField !== undefined)
    ) {
      return present(current)
    }
    return current
  }
  return await convert(value, inferExprType(value, ctx))
}
