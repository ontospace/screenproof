import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { typeKey } from "./lower-type-shapes"
import { PRIM_STRING } from "./lower-types"
import { hasSlotPayload, readSlots } from "./slot-layout"
import { evaluateSourceOnce, observeOption } from "./source-evaluation"
import type { IrExpr, IrType } from "./types"

const literal = (value: string): IrExpr => ({ kind: "string", value })
const asOptions = (items: IrExpr, elem: IrType, ctx: ExprLowerCtx): IrExpr => {
  ctx.usePrelude("SpWrapSlots")
  return { kind: "call", name: "SpWrapSlots", args: [items], returnType: { kind: "seq", elem: { kind: "option", inner: elem, holeOnly: true } } }
}

/** includes and at perform Get even on missing properties. indexOf and
 * lastIndexOf must retain the outer slot for the HasProperty test. A
 * dense array can also be searched for an optional primitive value. */
export const prepareSearch = (receiver: IrExpr, method: string, needle: IrExpr | undefined, ctx: ExprLowerCtx): IrExpr => {
  if (!["at", "includes", "indexOf", "lastIndexOf"].includes(method)) return receiver
  const owner = resolveTypeAlias(inferExprType(receiver, ctx), ctx.typeDecls)
  if (owner.kind !== "seq") return receiver
  ctx.readArraySlot?.(owner.elem)
  const elem = resolveTypeAlias(owner.elem, ctx.typeDecls)
  if (needle && method !== "at" && (elem.kind === "prim" || elem.kind === "literal") && resolveTypeAlias(inferExprType(needle, ctx), ctx.typeDecls).kind === "option") {
    return asOptions(receiver, owner.elem, ctx)
  }
  return method === "at" || method === "includes" ? readSlots(receiver, elem, ctx) : receiver
}

/** A split always creates a new, dense sequence. When assigning it to a
 * sparse array type, establish the presence of each new slot explicitly. */
export const splitString = (receiver: IrExpr, separator: IrExpr | undefined, ctx: ExprLowerCtx): IrExpr | undefined => {
  const sep: IrExpr = separator ?? { kind: "null", isUndefined: true }
  const type = resolveTypeAlias(inferExprType(sep, ctx), ctx.typeDecls)
  const helper = type.kind === "option" ? "StrSplitMaybe" : "StrSplit"
  const base = type.kind === "option" ? resolveTypeAlias(type.inner, ctx.typeDecls) : type
  if (sep.kind !== "null" && (base.kind !== "prim" || base.name !== "string")) return
  ctx.usePrelude(helper)
  const split: IrExpr = { kind: "call", name: helper, args: [receiver, sep], returnType: { kind: "seq", elem: PRIM_STRING }, sourceMethod: "split" }
  const expected = ctx.expectedType && resolveTypeAlias(ctx.expectedType, ctx.typeDecls)
  if (expected?.kind !== "seq" || expected.elem.kind !== "option") return split
  const lifted = asOptions(split, PRIM_STRING, ctx)
  return hasSlotPayload(expected.elem) ? asOptions(lifted, expected.elem.inner, ctx) : lifted
}

const renderItems = async (receiver: IrExpr, elem: IrType, sep: IrExpr, ctx: ExprLowerCtx, visited: ReadonlySet<string>): Promise<IrExpr | undefined> => {
  const keyType = typeKey(elem)
  if (visited.has(keyType)) return
  ctx.readArraySlot?.(elem)
  const items = readSlots(receiver, elem, ctx)
  const payload = elem.kind === "option" ? resolveTypeAlias(elem.inner, ctx.typeDecls) : elem
  if (payload.kind === "seq") {
    // An array-valued element uses its own comma join. A hole in the
    // outer sequence still leaves the outer separator in place.
    const index = ctx.freshTemp?.("spJoinIndex") ?? "spJoinIndex"
    const key: IrExpr = { kind: "var", name: index }
    let supported = true
    const mapped = await evaluateSourceOnce(items, ctx, "spJoinInput", async (value) => {
      const slot: IrExpr = { kind: "index", target: value, index: key }
      const nested: IrExpr = elem.kind === "option" ? { kind: "field", target: slot, field: "value", unwrapOption: true } : slot
      const part = await renderItems(nested, resolveTypeAlias(payload.elem, ctx.typeDecls), literal(","), ctx, new Set([...visited, keyType]))
      if (!part) {
        supported = false
        return value
      }
      const len: IrExpr = { kind: "len", target: value }
      const guard: IrExpr = {
        kind: "binop",
        op: "&&",
        left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: key },
        right: { kind: "binop", op: "<", left: key, right: len },
      }
      const body: IrExpr = { kind: "ternary", cond: { kind: "isVariant", target: observeOption(slot, elem, ctx), ctorName: "Some" }, thenExpr: part, elseExpr: literal("") }
      return { kind: "seqInit", len, guard, name: index, elemType: PRIM_STRING, body }
    })
    if (!supported) return
    ctx.usePrelude("StrJoin")
    return { kind: "call", name: "StrJoin", args: [mapped, sep], sourceMethod: "join" }
  }
  const helper = elem.kind === "option" ? "StrJoinSlots" : "StrJoin"
  ctx.usePrelude(helper)
  return { kind: "call", name: helper, args: [items, sep], sourceMethod: "join" }
}

export const joinArray = async (receiver: IrExpr, separator: IrExpr | undefined, ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  const owner = resolveTypeAlias(inferExprType(receiver, ctx), ctx.typeDecls)
  const elem = owner.kind === "seq" ? resolveTypeAlias(owner.elem, ctx.typeDecls) : { kind: "unknown" as const }
  let sep = !separator || separator.kind === "null" ? literal(separator?.isUndefined === false ? "null" : ",") : separator
  const type = resolveTypeAlias(inferExprType(sep, ctx), ctx.typeDecls)
  if (type.kind === "option") {
    ctx.usePrelude("SpJoinSeparator")
    sep = { kind: "call", name: "SpJoinSeparator", args: [sep], returnType: PRIM_STRING }
  }
  return await renderItems(receiver, elem, sep, ctx, new Set())
}
