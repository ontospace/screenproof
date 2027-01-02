import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { lowerUtf16StringIndex, projectUtf16Value } from "./lower-utf16"
import { instDecl } from "./lower-type-shapes"
import { logicalFields, owned, ownFlag, readOwnFlag } from "./record-own-properties"
import { evaluateSourceOnce, observeOption } from "./source-evaluation"
import { ownSlot, readSlot } from "./slot-layout"
import type { IrExpr, IrType } from "./types"

/** A guarded reference and a required one select the same payload. For
 * a required lookup Dafny checks the Some constructor on the current path.
 * TypeScript's non-null assertion does not establish this precondition. */
export const requiredReceiver = (receiver: IrExpr, ctx: ExprLowerCtx): IrExpr =>
  resolveTypeAlias(inferExprType(receiver, ctx), ctx.typeDecls).kind === "option" ? { kind: "field", target: receiver, field: "value", unwrapOption: true } : receiver

/** Place the entire remaining optional chain under the presence guard.
 * Only the receiver is evaluated on a short-circuit. Observe dense inputs
 * as well, so source replay can distinguish holes in the original arrays. */
export const optionalReceiver = async (receiver: IrExpr, ctx: ExprLowerCtx, use: (target: IrExpr, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>): Promise<IrExpr> => {
  if (receiver.kind === "null") return { kind: "null", isUndefined: true }
  const owner = resolveTypeAlias(inferExprType(receiver, ctx), ctx.typeDecls)
  ctx.usePrelude("OptionIsSome")
  return await evaluateSourceOnce(
    receiver,
    ctx,
    "spReceiver",
    async (value) => {
      const scope = value.kind === "var" ? { ...ctx, irVarTypes: new Map(ctx.irVarTypes).set(value.name, owner) } : ctx
      const result = await use(requiredReceiver(value, scope), scope)
      return {
        kind: "ternary",
        cond: { kind: "call", name: "OptionIsSome", args: [observeOption(value, owner, scope)] },
        thenExpr: observeOption(result, resolveTypeAlias(inferExprType(result, scope), scope.typeDecls), scope),
        elseExpr: { kind: "null", isUndefined: true },
      }
    },
    owner
  )
}

/** Resolve a user property or index after lexical bindings and type aliases
 * are available. A required access to an Option emits its selector directly:
 * Bayleaf must prove the Some constructor on the path to that access. */
export const projectAccess = async (receiver: IrExpr, key: string | IrExpr, optional: boolean, ctx: ExprLowerCtx): Promise<IrExpr> => {
  const owner = resolveTypeAlias(inferExprType(receiver, ctx), ctx.typeDecls)
  if (optional && receiver.kind === "null") return { kind: "null", isUndefined: true }
  if (optional && owner.kind === "option" && receiver.kind !== "var" && receiver.kind !== "result") {
    return await evaluateSourceOnce(
      receiver,
      ctx,
      "spAccess",
      async (observed) =>
        projectObservedAccess(observed, key, optional, owner, {
          ...ctx,
          irVarTypes: observed.kind === "var" ? new Map(ctx.irVarTypes).set(observed.name, owner) : ctx.irVarTypes,
        }),
      owner
    )
  }
  return projectObservedAccess(receiver, key, optional, owner, ctx)
}

const projectObservedAccess = (receiver: IrExpr, key: string | IrExpr, optional: boolean, owner: IrType, ctx: ExprLowerCtx): IrExpr => {
  const type = owner.kind === "option" ? resolveTypeAlias(owner.inner, ctx.typeDecls) : owner
  const target: IrExpr = owner.kind === "option" ? { kind: "field", target: receiver, field: "value", unwrapOption: true } : receiver
  const decl = type.kind === "named" ? ctx.typeDecls?.get(type.name) : undefined
  // A string dictionary does not have a built-in size or length. Ordinary
  // property access must prove that the key belongs to its data projection.
  const selector =
    type.kind === "map" && type.objectProperties
      ? typeof key === "string"
        ? { kind: "string" as const, value: key }
        : projectUtf16Value(key, type.key, ctx)
      : typeof key !== "string" && key.kind === "string" && (decl?.kind === "record" || decl?.kind === "datatype")
        ? key.value
        : key
  const fields = decl?.kind === "record" ? decl.fields : decl?.kind === "datatype" ? decl.variants.flatMap((variant) => variant.fields) : []
  if (fields.some((field) => field.ownKey !== undefined && field.name === selector)) {
    ctx.addTrustNote({
      kind: "unlowerable-expr",
      name: String(selector),
      reason: "This property is outside the resolved source record shape.",
      filePath: ctx.filePath,
      line: ctx.lineOfPos(0),
    })
    return { kind: "raw", code: "/* unlowerable record field */ __Unlowerable__" }
  }
  const isField =
    decl?.kind === "record"
      ? decl.fields.some((f) => f.name === selector)
      : decl?.kind === "datatype" && (decl.tagField === selector || decl.variants.some((v) => v.fields.some((f) => f.name === selector)))
  const projection: IrExpr =
    typeof selector !== "string"
      ? type.kind === "prim" && type.name === "string"
        ? (lowerUtf16StringIndex(target, selector, ctx) ?? { kind: "raw", code: "/* unlowerable string property key */ __Unlowerable__" })
        : type.kind === "seq"
          ? readSlot({ kind: "index", target, index: selector, arraySlot: type.elem }, type.elem, ctx)
          : { kind: "index", target, index: selector }
      : !isField && (selector === "length" || (selector === "size" && !(type.kind === "prim" && type.name === "string")))
        ? { kind: "len", target }
        : { kind: "field", target, field: selector }

  if (!optional || owner.kind !== "option") return projection
  ctx.usePrelude("OptionIsSome")
  const projectedType = resolveTypeAlias(inferExprType(projection, ctx), ctx.typeDecls)
  return {
    kind: "ternary",
    cond: { kind: "call", name: "OptionIsSome", args: [receiver] },
    thenExpr: projectedType.kind === "option" ? projection : { kind: "call", name: "Some", args: [projection] },
    elseExpr: { kind: "null", isUndefined: true },
  }
}

/** Reflect only properties covered by the plain-data record model. A field
 * that is outside a structural view can still exist on the JavaScript object. */
export const ownRecordProperty = async (receiver: IrExpr, key: IrExpr, ctx: ExprLowerCtx): Promise<IrExpr | undefined> => {
  const target = requiredReceiver(receiver, ctx)
  const type = resolveTypeAlias(inferExprType(target, ctx), ctx.typeDecls)
  if (type.kind === "seq") {
    // Other property names can be present on a JS array independently
    // of its elements. Only a canonical array index has a slot here.
    const index = key.kind === "string" && String(Number(key.value)) === key.value ? Number(key.value) : key.kind === "int" && key.raw === undefined ? key.value : undefined
    if (index === undefined || !Number.isInteger(index) || index < 0 || index >= 0xffffffff) return
    ctx.readArraySlot?.(type.elem)
    const elem = resolveTypeAlias(type.elem, ctx.typeDecls)
    if (ctx.typeEnv?.slotValues && elem.kind === "option" && !elem.holeOnly) return
    return ownSlot(target, { kind: "int", value: index }, elem.kind === "option" && !!elem.holeOnly)
  }
  if (key.kind !== "string" || target !== receiver) return undefined
  const decl = instDecl(type, ctx.typeDecls)
  if (decl?.kind !== "record" || !logicalFields(decl.fields).some((field) => field.name === key.value)) return undefined
  const flag = ownFlag(decl.fields, key.value)
  return flag ? readOwnFlag(target, flag) : await evaluateSourceOnce(target, ctx, "spOwnReceiver", async () => owned, type)
}
