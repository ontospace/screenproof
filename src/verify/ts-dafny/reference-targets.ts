import type { TsModule } from "../ast-utils"
import { lowerTsExpr, type ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias, substituteType, typeBindings } from "./lower-type-aliases"
import { hasSlotPayload } from "./slot-layout"
import type { IrExpr, IrType } from "./types"

type Expression = import("../../lang/ts").Expression

/** Lower the receiver as it is evaluated along the path to the mutation.
 * A required access to a nullable reference still has a Dafny Some obligation. */
export const referenceReceiver = async (
  source: Expression,
  ts: TsModule,
  ctx: ExprLowerCtx
): Promise<{ readonly name: string; readonly base: IrExpr; readonly type: IrType } | undefined> => {
  let root = source
  while (ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root) || ts.isParenthesizedExpression(root) || ts.isNonNullExpression(root)) {
    if ((ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root)) && root.questionDotToken) return undefined
    root = root.expression
  }
  if (!ts.isIdentifier(root)) return undefined
  const name = ctx.localNameMap?.get(root.text) ?? root.text
  const value = await lowerTsExpr(source, ctx)
  const type = resolveTypeAlias(inferExprType(value, ctx), ctx.typeDecls)
  return type.kind === "option"
    ? { name, base: { kind: "field", target: value, field: "value", unwrapOption: true }, type: resolveTypeAlias(type.inner, ctx.typeDecls) }
    : { name, base: value, type }
}

export const referenceFieldType = (type: IrType, property: string, ctx: ExprLowerCtx): IrType | undefined => {
  if (type.kind !== "named") return undefined
  const declaration = ctx.typeDecls?.get(type.name)
  if (declaration?.kind !== "record") return undefined
  const field = declaration.fields.find((candidate) => candidate.ownKey === undefined && candidate.name === property)
  const bindings = typeBindings(declaration.typeParams, type.typeArgs)
  return field && bindings ? substituteType(field.type, bindings) : undefined
}

export const liftReferenceOption = (value: IrExpr, expected: IrType, ctx: ExprLowerCtx): IrExpr => {
  if (hasSlotPayload(expected)) {
    const actual = resolveTypeAlias(inferExprType(value, ctx), ctx.typeDecls)
    if (hasSlotPayload(actual)) return value
    return { kind: "call", name: "Some", args: [liftReferenceOption(value, expected.inner, ctx)], returnType: expected }
  }
  if (resolveTypeAlias(expected, ctx.typeDecls).kind !== "option" || value.kind === "null" || resolveTypeAlias(inferExprType(value, ctx), ctx.typeDecls).kind === "option")
    return value
  if (value.kind === "ternary") {
    return { ...value, thenExpr: liftReferenceOption(value.thenExpr, expected, ctx), elseExpr: liftReferenceOption(value.elseExpr, expected, ctx) }
  }
  // Keep the exact slot layout on literals. Otherwise inference turns
  // the outer presence bit into an ordinary nullable reference and the
  // fresh sequence loses its child identity shadow on assignment.
  return { kind: "call", name: "Some", args: [value], ...(expected.kind === "option" && expected.holeOnly ? { returnType: expected } : {}) }
}
