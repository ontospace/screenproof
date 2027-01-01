import { childrenOf } from "./ir-children"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { resolveTypeAlias } from "./lower-type-aliases"
import { hasSlotPayload, readSlots } from "./slot-layout"
import type { IrExpr, IrModule } from "./types"

/** Get on a missing property produces undefined. Both spread and
 * toReversed create a new own property even in this case. Plain slice,
 * concat and in-place reverse preserve the set of missing properties. */
export const materializedArrayCopy = (source: IrExpr, operation: "SeqCopy" | "SeqReverse", ctx: ExprLowerCtx): IrExpr => {
  const type = resolveTypeAlias(inferExprType(source, ctx), ctx.typeDecls)
  let items = source
  if (type.kind === "seq" && hasSlotPayload(type.elem)) {
    ctx.usePrelude("SpWrapSlots")
    items = { kind: "call", name: "SpWrapSlots", args: [readSlots(source, type.elem, ctx)], returnType: type }
  }
  ctx.usePrelude(operation)
  return {
    kind: "call",
    name: operation,
    args: [items],
    materializeHoles: true,
    ...(operation === "SeqReverse" ? { sourceMethod: "toReversed" } : {}),
    ...(type.kind === "seq" ? { returnType: type } : {}),
  }
}

/** Select the richer slot representation before constructing the sparse
 * module. The cheaper representation is sufficient when the program
 * observes only Get, since a missing key and an own undefined agree. */
export const observesMaterializedSlots = (mod: IrModule): boolean => {
  let copy = false,
    own = false
  const seen = new Set<IrExpr>()
  const visit = (e: IrExpr) => {
    if (seen.has(e) || (e.kind === "quant" && e.elementRefinement)) return
    seen.add(e)
    if (e.kind === "call") {
      if (e.materializeHoles) copy = true
      if (e.ownSlotTest || ["SeqIndexOf", "SeqIndexOfClamp", "SeqLastIndexOf", "SeqLastIndexOfClamp"].includes(e.name)) own = true
    }
    for (const child of childrenOf(e)) visit(child)
  }
  for (const fn of mod.sourceFunctions?.values() ?? mod.functions) {
    for (const e of [...fn.requires, ...fn.ensures, ...fn.decreases, ...collectExprsFromStmts(fn.body)]) visit(e)
    if (fn.bodyExpr) visit(fn.bodyExpr)
  }
  return copy && own
}
