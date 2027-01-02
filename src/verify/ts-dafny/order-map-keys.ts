import { term, type Term } from "./number-order"
import { coalesceZero } from "./order-signed"
import type { NumericContext } from "./order-collections"
import { PRIM_BOOL } from "./lower-types"
import type { IrExpr, IrType } from "./types"

// Canonicalize the key only. The stored value still has its sign.
export const collectionKey = (t: IrType, v: Term, ctx: NumericContext): IrExpr => {
  const expr = ctx.select(t, v)
  if (ctx.signedZero && ctx.physical(t) === "rank") return coalesceZero(expr)
  return ctx.fp && ctx.physical(t) === "rank" ? { kind: "call", name: "SpFpKey", args: [expr] } : expr
}

type Bin = Extract<IrExpr, { kind: "binop" }>
export const collectionOperation = async (e: Bin, l: Term, ctx: NumericContext): Promise<Term | undefined> => {
  if (e.op === "in" || e.op === "!in") {
    const r = await ctx.value(e.right)
    const target = ctx.base(r.type)
    const key = target?.kind === "map" ? target.key : target?.kind === "set" ? target.elem : undefined
    if (key) return term({ ...e, left: collectionKey(key, l, ctx), right: r.expr }, "other", PRIM_BOOL)
  }
  if (e.op === "+" || e.op === "-" || e.op === "*") {
    const t = ctx.base(l.type)
    if (t?.kind === "set" || t?.kind === "map") {
      const domain: IrType = t.kind === "map" && e.op === "-" ? { kind: "set", elem: t.key } : t
      return term({ ...e, left: l.expr, right: (await ctx.value(e.right, domain)).expr }, "other", l.type)
    }
  }
  return undefined
}
