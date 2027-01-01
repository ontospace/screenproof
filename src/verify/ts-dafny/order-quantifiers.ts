import { PRIM_BOOL, PRIM_INT } from "./lower-types"
import { boundQuantifier, type NumericContext } from "./order-collections"
import { cannotEncode, term, type Form, type Term } from "./number-order"
import { nativeValueType } from "./native-float"
import type { IrExpr, IrType } from "./types"

type Quant = Extract<IrExpr, { kind: "quant" }>
type Scope = (name: string, binding: { form: Form; type: IrType }, body: () => Term) => Term

export const orderQuantifier = (e: Quant, ctx: NumericContext, scoped: Scope, numberIn: (t: IrType) => boolean): Term => {
  const vars = e.vars.map((v) => {
    const type = v.type ?? PRIM_INT
    // Sequence indices and user `int` binders range over mathematical
    // integers. Map/Set domain checks must visit every key, including
    // negative fractions and NaN, in the actual representation.
    const integral = type.kind === "prim" && type.runtime !== "bigint" && (type.name === "int" || type.name === "nat")
    const form = e.elementRefinement ? ctx.physical(type) : integral ? "integer" : ctx.physical(type)
    if (form === "other" && numberIn(type)) return cannotEncode()
    const decl = ctx.fp ? { ...v, type: nativeValueType(type, form) } : v
    return { form, type, decl }
  })
  const bind = (i: number): Term => {
    const item = vars[i]
    return item ? scoped(item.decl.name, { form: item.form, type: item.type }, () => bind(i + 1)) : ctx.value(e.body)
  }
  const body = bind(0)
  if (body.form !== "other") return cannotEncode()
  return term({ ...boundQuantifier(e, body.expr, ctx), vars: vars.map((v) => v.decl) }, "other", PRIM_BOOL)
}
