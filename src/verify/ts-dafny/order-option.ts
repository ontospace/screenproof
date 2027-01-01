import { PRIM_BOOL, PRIM_INT } from "./lower-types"
import { bin, term, type Term } from "./number-order"
import type { NumericContext } from "./order-collections"
import type { IrExpr, IrType } from "./types"

export const optionalOperand = (v: Term, ctx: Pick<NumericContext, "base" | "physical">) => {
  const type = ctx.base(v.type)
  if (type?.kind !== "option" || ctx.physical(type.inner) !== "rank") return undefined
  const test = (ctorName: string): IrExpr => ({ kind: "isVariant", target: v.expr, ctorName })
  const payload = term({ kind: "field", target: v.expr, field: "value", unwrapOption: true }, "rank", type.inner)
  return { test, payload }
}

/** ToNumber is total for these three alternatives. Test the constructor before
 * projecting so holes yield NaN and explicit null yields positive zero. */
export const numericOperand = (v: Term, ctx: NumericContext, constant: (n: number) => Term): Term => {
  const slot = optionalOperand(v, ctx)
  if (!slot) return v
  return term(
    {
      kind: "ternary",
      cond: slot.test("Some"),
      thenExpr: slot.payload.expr,
      elseExpr: { kind: "ternary", cond: slot.test("Null"), thenExpr: constant(0).expr, elseExpr: constant(NaN).expr },
    },
    "rank",
    PRIM_INT
  )
}

export const optionalPredicate = (name: string, x: Term, ctx: NumericContext, unary: (name: string, x: Term) => Term): Term | undefined => {
  if (!["IsSafeInt", "IsFinite", "IsInteger", "IsNaN"].includes(name)) return
  const slot = optionalOperand(x, ctx)
  if (slot) return term(bin("&&", slot.test("Some"), unary(name, slot.payload).expr), "other", PRIM_BOOL)
}

/** A conditional initializer can have no explicit annotation. Preserve the
 * nullish branch rather than casting an absent value into the Number sort. */
export const optionBranches = (cond: IrExpr, t: Term, f: Term, expected: IrType | undefined, ctx: NumericContext): Term | undefined => {
  const yes = ctx.base(t.type)
  const no = ctx.base(f.type)
  const hasAbsence = t.expr.kind === "null" || f.expr.kind === "null" || yes?.kind === "option" || no?.kind === "option"
  if (!hasAbsence) return
  const inferred = (): IrType | undefined => {
    if (yes?.kind === "option") return yes
    if (no?.kind === "option") return no
    // Optional chaining can also produce a concrete Boolean, string or
    // record. Retain that payload type for the subsequent presence test.
    const present = t.expr.kind === "null" ? f.type : f.expr.kind === "null" ? t.type : undefined
    if (present && present.kind !== "unknown") return { kind: "option", inner: present, absence: "both" }
    if (t.form === "rank" || f.form === "rank" || t.form === "integer" || f.form === "integer") return { kind: "option", inner: PRIM_INT, absence: "both" }
    return undefined
  }
  const type = expected?.kind === "option" ? expected : inferred()
  if (type?.kind !== "option") return
  return term({ kind: "ternary", cond, thenExpr: ctx.select(type, t), elseExpr: ctx.select(type, f) }, "other", type)
}
