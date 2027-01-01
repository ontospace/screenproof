import { instDecl, typeKey } from "./lower-type-shapes"
import { finiteTypeValues, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { logicalFields } from "./record-own-properties"
import type { IrField, IrType } from "./types"

const optionKinds = (type: Extract<IrType, { kind: "option" }>): readonly string[] => {
  const missing = type.absence ?? "undefined"
  return missing === "both" ? ["undefined", "null"] : [missing]
}

const primitiveFamily = (type: Extract<IrType, { kind: "prim" }>): string =>
  type.runtime === "bigint" ? "bigint" : type.name === "int" || type.name === "real" || type.name === "nat" ? "number" : type.name

/** Whether every value described by `actual` can inhabit `model`. Extra
 * properties of a structural input remain available through its source type. */
export const typeCovers = (actual: IrType, model: IrType, env: TypeEnv, checked: ReadonlySet<string> = new Set()): boolean => {
  if (actual.kind === "unknown" || model.kind === "unknown") return false
  const aKey = typeKey(actual)
  const bKey = typeKey(model)
  if (aKey === bKey) return true
  const pair = JSON.stringify([aKey, bKey])
  if (checked.has(pair)) return true
  const seen = new Set([...checked, pair])
  const covers = (a: IrType, b: IrType): boolean => typeCovers(a, b, env, seen)
  const finiteModel = finiteTypeValues(model, env)
  if (finiteModel !== undefined) {
    const finiteActual = finiteTypeValues(actual, env)
    if (finiteActual === undefined || finiteActual.some((v) => !finiteModel.includes(v))) return false
  }
  const a = resolveTypeAlias(actual, env.decls)
  const b = resolveTypeAlias(model, env.decls)
  if (b.kind === "prim" && b.name === "nat" && !(a.kind === "prim" && a.name === "nat")) {
    const values = finiteTypeValues(actual, env)
    return values !== undefined && values.every((v) => typeof v === "number" && Number.isSafeInteger(v) && v >= 0)
  }
  if (b.kind === "option") {
    if (a.kind !== "option") return !b.absentOnly && covers(actual, b.inner)
    if (optionKinds(a).some((k) => !optionKinds(b).includes(k))) return false
    return a.absentOnly === true || (!b.absentOnly && covers(a.inner, b.inner))
  }
  if (a.kind === "literal" && b.kind === "prim") {
    const literalFamily = typeof a.value === "boolean" ? "bool" : typeof a.value
    return literalFamily === primitiveFamily(b)
  }
  if (a.kind === "prim" && b.kind === "prim") return primitiveFamily(a) === primitiveFamily(b)
  if ((a.kind === "seq" && b.kind === "seq") || (a.kind === "set" && b.kind === "set")) return covers(a.elem, b.elem)
  if (a.kind === "tuple" && b.kind === "tuple") return a.elems.length === b.elems.length && a.elems.every((elem, i) => covers(elem, b.elems[i]!))
  if (a.kind === "map" && b.kind === "map") return a.objectProperties === b.objectProperties && covers(a.key, b.key) && covers(a.value, b.value)
  if (a.kind === "result" && b.kind === "result") return covers(a.ok, b.ok) && covers(a.err, b.err)
  if (a.kind !== "named" || b.kind !== "named") return false
  const ad = instDecl(a, env.decls)
  const bd = instDecl(b, env.decls)
  const fieldsCovered = (as: readonly IrField[], bs: readonly IrField[]): boolean =>
    logicalFields(bs).every((f) => {
      const actualField = as.find((field) => field.ownKey === undefined && field.name === f.name)
      if (actualField === undefined) return f.optional === true
      return (f.optional === true || actualField.optional !== true) && covers(actualField.type, f.type)
    })
  if (ad?.kind === "record" && bd?.kind === "record") return fieldsCovered(ad.fields, bd.fields)
  if (ad?.kind === "datatype" && ad.tagField !== undefined && bd?.kind === "record") {
    return ad.variants.every((variant) => fieldsCovered([...variant.fields, { name: ad.tagField!, type: { kind: "literal", value: variant.tag! } }], bd.fields))
  }
  if (ad?.kind === "datatype" && bd?.kind === "datatype" && ad.tagField !== undefined && ad.tagField === bd.tagField) {
    return ad.variants.every((variant) => {
      const other = bd.variants.find((v) => v.tag === variant.tag)
      return other !== undefined && fieldsCovered(variant.fields, other.fields)
    })
  }
  return false
}
