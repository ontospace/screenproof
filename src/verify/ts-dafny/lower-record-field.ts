import { everyAsync } from "../../lang/ts/async"
import type { ExprLowerCtx } from "./lower-expr"
import { carrierKey } from "./lower-type-shapes"
import { resolveTypeAlias } from "./lower-type-aliases"
import { typeCovers } from "./lower-type-compatibility"
import { projectUtf16Value } from "./lower-utf16"
import type { IrExpr, IrType, IrTypeDecl } from "./types"

type Infer = (expr: IrExpr, ctx: ExprLowerCtx) => IrType
export type RecordValue = { readonly value: IrExpr; readonly type: IrType }

/** Literal subsets and allowed absence tags share their carrier types. Their
 * domains are enforced by proof obligations on the constructed fields. */
export const fieldCarriersFit = (source: IrType, target: IrType, decls: ReadonlyMap<string, IrTypeDecl>): boolean => {
  const actual = resolveTypeAlias(source, decls)
  const expected = resolveTypeAlias(target, decls)
  const fit = (a: IrType, b: IrType): boolean => fieldCarriersFit(a, b, decls)
  if (actual.kind === "unknown") return true
  if (actual.kind === "option" && expected.kind === "option") return actual.absentOnly === true || fit(actual.inner, expected.inner)
  if (actual.kind === "seq" && expected.kind === "seq") return fit(actual.elem, expected.elem)
  if (actual.kind === "set" && expected.kind === "set") return fit(actual.elem, expected.elem)
  if (actual.kind === "tuple" && expected.kind === "tuple") return actual.elems.length === expected.elems.length && actual.elems.every((part, i) => fit(part, expected.elems[i]!))
  if (actual.kind === "map" && expected.kind === "map")
    return actual.objectProperties === expected.objectProperties && fit(actual.key, expected.key) && fit(actual.value, expected.value)
  if (actual.kind === "result" && expected.kind === "result") return fit(actual.ok, expected.ok) && fit(actual.err, expected.err)
  const isNumber = (type: IrType): boolean =>
    (type.kind === "prim" && type.runtime !== "bigint" && (type.name === "int" || type.name === "nat" || type.name === "real")) ||
    (type.kind === "literal" && typeof type.value === "number")
  if (isNumber(actual) && isNumber(expected)) return true
  const key = (type: IrType): string => (type.kind === "literal" ? (typeof type.value === "boolean" ? "bool" : typeof type.value) : carrierKey(type, decls))
  return key(actual) === key(expected)
}

export const runtimeValueType = (expr: IrExpr, inferred: IrType): IrType => {
  if (expr.kind === "string" || expr.kind === "bool") return { kind: "literal", value: expr.value }
  if ((expr.kind === "int" && expr.raw === undefined) || expr.kind === "real") {
    if (Number.isFinite(expr.value)) return { kind: "literal", value: expr.value }
  }
  if (expr.kind === "null") return { kind: "option", inner: { kind: "prim", name: "bool" }, absence: expr.isUndefined === false ? "null" : "undefined", absentOnly: true }
  return inferred
}

const coversValue = async (source: RecordValue, target: IrType, ctx: ExprLowerCtx, infer: Infer): Promise<boolean> => {
  const env = ctx.typeEnv
  if (!env) return false
  const expected = resolveTypeAlias(target, env.decls)
  if (source.value.kind === "ternary") {
    return await everyAsync([source.value.thenExpr, source.value.elseExpr], async (value) => await coversValue({ value, type: infer(value, ctx) }, target, ctx, infer))
  }
  if (source.value.kind === "seq" && expected.kind === "seq") {
    return await everyAsync(source.value.elems, async (value) => await coversValue({ value, type: infer(value, ctx) }, expected.elem, ctx, infer))
  }
  if (source.value.kind === "tuple" && expected.kind === "tuple") {
    return (
      source.value.elems.length === expected.elems.length &&
      (await everyAsync(source.value.elems, async (value, i) => await coversValue({ value, type: infer(value, ctx) }, expected.elems[i]!, ctx, infer)))
    )
  }
  return await typeCovers(runtimeValueType(source.value, source.type), target, env)
}

/** Use the proven UTF-16 conversion at a numeric field boundary. Retain a
 * separate obligation when the value's type does not cover the field domain. */
export const modelRecordField = async (
  source: RecordValue,
  target: IrType,
  ctx: ExprLowerCtx,
  infer: Infer
): Promise<{ readonly value: IrExpr; readonly check: boolean } | undefined> => {
  const env = ctx.typeEnv
  if (!env) return undefined
  const sourceCtx = source.value.kind === "var" ? { ...ctx, irVarTypes: new Map(ctx.irVarTypes).set(source.value.name, source.type) } : ctx
  const expected = resolveTypeAlias(target, env.decls)
  const original = resolveTypeAlias(source.type, env.decls)
  const lift = expected.kind === "option" && original.kind !== "option"
  const payload = lift ? expected.inner : target
  const unwrap = expected.kind !== "option" && original.kind === "option" && !original.absentOnly && fieldCarriersFit(original.inner, payload, env.decls)
  const selected: IrExpr = unwrap ? { kind: "field", target: source.value, field: "value", unwrapOption: true } : source.value
  const projected = projectUtf16Value(selected, payload, sourceCtx)
  const actual = projected === source.value ? source.type : projected === selected && unwrap ? original.inner : infer(projected, sourceCtx)
  if (actual.kind !== "unknown" && !fieldCarriersFit(actual, payload, env.decls)) return undefined
  const check = !(await coversValue({ value: projected, type: actual }, target, sourceCtx, infer))
  if (!lift) return { value: projected, check }
  ctx.usePrelude("Option")
  return { value: { kind: "call", name: "Some", args: [projected] }, check }
}
