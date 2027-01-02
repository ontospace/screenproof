import type { ExprLowerCtx } from "./lower-expr"
import type { IrExpr, IrType } from "./types"

/** A JavaScript value in a presence test. An array hole can propagate through
 * a local binding or return type which TypeScript reports as nonoptional.
 * Some is transparent during JS evaluation. Only a lowering that establishes
 * presence can represent it by an unconditional datatype constructor. */
export const observeOption = (value: IrExpr, type: IrType, ctx: ExprLowerCtx): IrExpr => {
  ctx.usePrelude("Option")
  return type.kind === "option" || type.kind === "unknown" || value.kind === "null"
    ? value
    : { kind: "call", name: "Some", args: [value], returnType: { kind: "option", inner: type } }
}

/** A desugaring may read its operand multiple times or need only its known
 * type. Keep any original evaluation, including effects of nested calls. */
export const evaluateSourceOnce = async (
  value: IrExpr,
  ctx: ExprLowerCtx,
  prefix: string,
  body: (value: IrExpr) => IrExpr | Promise<IrExpr>,
  bindingType?: IrType
): Promise<IrExpr> => {
  // A projection of an already bound local has no further JavaScript
  // effects in the plain-data model. Preserve the projection in the VC.
  if (value.kind === "field" && (value.target.kind === "var" || (value.target.kind === "field" && value.target.target.kind === "var"))) return await body(value)
  switch (value.kind) {
    case "var":
    case "result":
    case "bool":
    case "int":
    case "real":
    case "string":
    case "null":
      return await body(value)
    default: {
      const name = ctx.freshTemp?.(prefix) ?? `${prefix}_1`
      return { kind: "let", name, value, ...(bindingType && bindingType.kind !== "unknown" ? { bindingType } : {}), body: await body({ kind: "var", name }) }
    }
  }
}
