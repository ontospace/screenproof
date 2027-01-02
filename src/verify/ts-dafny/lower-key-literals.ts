import type { TsExpression } from "../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { denseKeys } from "./lower-record-keys"
import { resolveTypeAlias } from "./lower-type-aliases"
import { enumerateKeys, keySequence } from "./record-key-order"
import type { IrExpr, IrType } from "./types"

type Lower = (source: TsExpression, ctx: ExprLowerCtx) => Promise<IrExpr>
type Key = Extract<IrExpr, { kind: "string" }>
const text = (value: string): Key => ({ kind: "string", value })
const symbols = new Set([
  "iterator",
  "asyncIterator",
  "hasInstance",
  "isConcatSpreadable",
  "match",
  "matchAll",
  "replace",
  "search",
  "species",
  "split",
  "toPrimitive",
  "toStringTag",
  "unscopables",
])

/** Literal constructions can supply a closed key domain. Annotations on
 * structural object or array parameters cannot. Keep initializers and key
 * expressions in source order. Accessor bodies never run during enumeration. */
export const literalOwnKeys = async (source: TsExpression, ctx: ExprLowerCtx, lower: Lower): Promise<IrExpr | undefined> => {
  const { ts } = ctx
  if (ts.isParenthesizedExpression(source)) return await literalOwnKeys(source.expression, ctx, lower)
  if (!ts.isObjectLiteralExpression(source) && !ts.isArrayLiteralExpression(source)) return
  const names: IrExpr[] = []
  const bindings: { name: string; value: IrExpr; bindingType?: IrType }[] = []
  const capture = (value: IrExpr, bindingType?: IrType): IrExpr => {
    if (value.kind === "null" || value.kind === "int" || value.kind === "string" || value.kind === "real" || value.kind === "bool") return value
    const temp = ctx.freshTemp?.("spProperty") ?? `spProperty_${bindings.length}`
    const name = ctx.allocLocal?.(temp) ?? temp
    bindings.push({ name, value, bindingType })
    return { kind: "var", name }
  }
  const initializer = async (expression: TsExpression) => capture(await lower(expression, { ...ctx, expectedType: undefined }))
  const keyOf = async (name: import("../../lang/ts").PropertyName): Promise<IrExpr | "symbol" | undefined> => {
    if (ts.isIdentifier(name) || ts.isStringLiteral(name)) return text(name.text)
    if (ts.isNumericLiteral(name)) return text(String(Number(name.text)))
    if (!ts.isComputedPropertyName(name)) return
    const e = name.expression
    if (ts.isStringLiteralLike(e)) return text(e.text)
    if (ts.isNumericLiteral(e)) return text(String(Number(e.text)))
    const builtin = await ctx.resolveIntrinsic?.(ts.isCallExpression(e) ? e.expression : e)
    if (builtin?.owner === "Symbol") {
      if (ts.isCallExpression(e)) {
        if (!builtin.member && (e.arguments.length === 0 || (e.arguments.length === 1 && ts.isStringLiteralLike(e.arguments[0]!)))) return "symbol"
      } else if (builtin.member && symbols.has(builtin.member)) return "symbol"
      return
    }
    const key = await lower(e, { ...ctx, expectedType: undefined })
    const type = resolveTypeAlias(inferExprType(key, ctx), ctx.typeDecls)
    return type.kind === "prim" && type.name === "string" ? capture(key, type) : undefined
  }
  if (ts.isArrayLiteralExpression(source)) {
    for (const [i, e] of source.elements.entries()) {
      if (ts.isSpreadElement(e)) return
      if (ts.isOmittedExpression(e)) continue
      names.push(text(String(i)))
      await initializer(e)
    }
  } else
    for (const property of source.properties) {
      if (ts.isSpreadAssignment(property)) return
      const key = await keyOf(property.name)
      if (!key) return
      // Only a non-computed colon property uses the prototype setter.
      const setter = ts.isPropertyAssignment(property) && !ts.isComputedPropertyName(property.name) && key !== "symbol" && key.kind === "string" && key.value === "__proto__"
      if (key !== "symbol" && !setter) names.push(key)
      if (ts.isPropertyAssignment(property)) await initializer(property.initializer)
      else if (ts.isShorthandPropertyAssignment(property)) {
        if (property.objectAssignmentInitializer) return
        await initializer(property.name)
      }
    }
  // Give [] an element type even when no keys survive. Keep the allocation
  // distinct from its sequence operand for comparisons of fresh snapshots.
  const result = denseKeys({ kind: "call", name: "SpLiteralKeys", args: [enumerateKeys(names)], returnType: keySequence }, ctx)
  return bindings.reduceRight<IrExpr>((body, binding) => ({ kind: "let", ...binding, body }), result)
}
