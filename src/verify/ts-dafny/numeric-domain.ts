import { childrenOf } from "./ir-children"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import type { IrExpr, IrType } from "./types"

/** Dafny represents BigInt as int. Retain its origin until every operand is
 * accounted for. Number and BigInt use different division and rounding rules. */
export const numericDomain = (ctx: ExprLowerCtx, exprs: readonly IrExpr[]): "number" | "bigint" | "mixed" => {
  let usesNumber = false
  let usesBigInt = false
  const account = (type: IrType): void => {
    const t = resolveTypeAlias(type, ctx.typeDecls)
    if (t.kind !== "prim") return
    if (t.runtime === "bigint") usesBigInt = true
    else if (t.name === "real" || t.name === "int" || t.name === "nat") usesNumber = true
  }
  // Expression projections may share subtrees. All observations here
  // use the same binding environment and only contribute domain flags.
  const seen = new Set<IrExpr>()
  const visit = (e: IrExpr): void => {
    if ((usesNumber && usesBigInt) || seen.has(e)) return
    seen.add(e)
    switch (e.kind) {
      case "var":
      case "result":
      case "int":
      case "real":
      case "field":
      case "index":
      case "len":
      case "call":
        // Only the typed numeric pass can certify the operand of BigInt().
        if (e.kind === "call" && e.name === "SpBigIntOfNumber") usesNumber = true
        if (e.kind === "call" && e.name === "SpNumberOfBigInt") usesBigInt = true
        account(inferExprType(e, ctx))
        break
    }
    for (const child of childrenOf(e)) visit(child)
  }
  for (const expr of exprs) visit(expr)
  return usesBigInt ? (usesNumber ? "mixed" : "bigint") : "number"
}
