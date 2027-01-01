import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { materializedArrayCopy } from "./slot-materialization"
import type { IrExpr } from "./types"

const setSpread = "spSetSpread"
const setSpreadCardinality = "spSetSpreadCardinality"

export const unresolvedSetSpread = (name: string): string | undefined => {
  if (name === setSpread) return "A Set spread needs its insertion order when it is observed as an array."
  if (name === setSpreadCardinality) return "Set spread cardinality requires an element equality model."
  return undefined
}

export const lowerSingleSpread = (source: IrExpr, ctx: ExprLowerCtx): IrExpr => {
  const type = resolveTypeAlias(inferExprType(source, ctx), ctx.typeDecls)
  if (type.kind === "set" || source.kind === "set" || (source.kind === "call" && source.name === "SeqToSet")) {
    return { kind: "call", name: setSpread, args: [source] }
  }
  return materializedArrayCopy(source, "SeqCopy", ctx)
}

/** A Set's cardinality fixes the spread's length independently of insertion
 * order. Do not expose the unordered Dafny Set as an ordered JS array. */
export const projectSingleSetSpread = (target: IrExpr, key: string, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (target.kind !== "call" || target.name !== setSpread || target.args[0] === undefined || key !== "length") return undefined
  const source = target.args[0]
  if (source.kind === "set" && source.elems.length === 0) return { kind: "len", target: source }
  const type = resolveTypeAlias(inferExprType(source, ctx), ctx.typeDecls)
  if (type.kind === "set") {
    const member = resolveTypeAlias(type.elem, ctx.typeDecls)
    const payload = member.kind === "option" ? resolveTypeAlias(member.inner, ctx.typeDecls) : member
    if (payload.kind === "prim" || payload.kind === "literal") return { kind: "len", target: source }
  }
  return { kind: "call", name: setSpreadCardinality, args: [source] }
}
