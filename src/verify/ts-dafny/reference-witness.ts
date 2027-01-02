import { sourceWitness } from "./contract-findings"
import { numberOrderCode } from "./number-order"
import { observesKeyOrder } from "./reference-key-order"
import { instDecl } from "./lower-type-shapes"
import { owned, ownProperty, unowned } from "./record-own-properties"
import { absentMetadata, call, createReferenceShapes, integer, metadataOf, nullId, seq, undefinedId, type ReferenceShape } from "./reference-shapes"
import { replayInputs } from "./replay-inputs"
import type { Value } from "./replay-values"
import type { IrExpr, IrField, IrFunction, IrModule, IrStmt, IrType } from "./types"

/** Construct the actual payload and shadow arguments of one realizable heap.
 * The emitted witness must discharge every lowered requirement of the root. */
export const referenceWitness = async (mod: IrModule, fn: IrFunction, name: string, signedInput?: readonly Value[]): Promise<IrModule | undefined> => {
  const source = mod.sourceFunctions?.get(fn.dafnyName)
  if (!source || fn.typeParams.length || source.params.length >= fn.params.length) return undefined
  let values = signedInput ?? (await sourceWitness(mod, fn))
  if (!values) {
    for (const candidate of await replayInputs(mod, source)) {
      values = candidate
      break
    }
  }
  if (!values) return undefined

  const declarations = new Map(mod.types.map((decl) => [decl.name, decl]))
  const { resolve, shapeOf } = createReferenceShapes(declarations, observesKeyOrder(fn))
  const mapEntries = (value: Value): [Value, Value][] | undefined =>
    value instanceof Map ? [...value] : value && typeof value === "object" && !(value instanceof Set) && !Array.isArray(value) ? Object.entries(value) : undefined
  const missing = (value: null | undefined): IrExpr => ({ kind: "null", isUndefined: value === undefined })
  const all = <T>(items: readonly (T | undefined)[]): readonly T[] | undefined => (items.every((item): item is T => item !== undefined) ? items : undefined)

  const fields = (value: object, members: readonly IrField[]) =>
    all(
      members.map((field) => {
        if (field.ownKey !== undefined) return ownProperty(field, Object.hasOwn(value, field.ownKey) ? owned : unowned)
        const property = (value as Record<string, Value>)[field.name]
        const expression = encode(property, field.type)
        return expression ? { name: field.name, value: expression } : undefined
      })
    )

  const encode = (value: Value, type: IrType): IrExpr | undefined => {
    const t = resolve(type)
    if (t.kind === "option") {
      if (value === undefined) return t.absence !== "null" ? missing(value) : undefined
      if (value === null) return t.absence === "both" || t.absence === "null" ? missing(value) : undefined
      const inner = !t.absentOnly ? encode(value, t.inner) : undefined
      return inner ? call("Some", inner) : undefined
    }
    if (t.kind === "prim" || t.kind === "literal") {
      if (t.kind === "literal" && value !== t.value) return undefined
      if (typeof value === "string" && (t.kind === "literal" || t.name === "string")) return { kind: "string", value }
      if (typeof value === "boolean" && (t.kind === "literal" || t.name === "bool")) return { kind: "bool", value }
      if (typeof value === "bigint" && t.kind === "prim" && t.runtime === "bigint") return { kind: "int", value: Number(value), raw: String(value) }
      // Only payload numbers carry ranks. Allocation IDs, indices and
      // mathematical integers retain their separate integer domains.
      if (signedInput && typeof value === "number" && (t.kind === "literal" || (t.name === "int" && !t.mathematical && t.runtime !== "bigint"))) {
        const rank = Object.is(value, -0) ? -1n : numberOrderCode(value)
        return { kind: "int", value: Number(rank), raw: String(rank) }
      }
      if (typeof value !== "number" || !Number.isSafeInteger(value)) return undefined
      if (t.kind === "prim" && (t.runtime === "bigint" || (t.name === "nat" && value < 0) || !["int", "nat", "real"].includes(t.name))) return undefined
      return t.kind === "prim" && t.name === "real" ? { kind: "real", value } : integer(value)
    }
    if (Array.isArray(value)) {
      if (t.kind === "seq") {
        const elem = t.elem
        const items = all(
          Array.from(value, (item, i) => {
            if (elem.kind !== "option" || !elem.holeOnly) return encode(item, elem)
            if (!Object.hasOwn(value, i)) return missing(undefined)
            if (elem.inputDefined && item === undefined) return undefined
            const payload = encode(item, elem.inner)
            return payload && call("Some", payload)
          })
        )
        return items ? seq(items) : undefined
      }
      if (t.kind === "tuple" && t.elems.length === value.length) {
        const elems = all(t.elems.map((item, index) => encode(value[index], item)))
        return elems ? { kind: "tuple", elems } : undefined
      }
      return undefined
    }
    if (t.kind === "map" && value instanceof Map !== !!t.objectProperties) {
      const pairs = mapEntries(value)
      if (!pairs) return undefined
      const entries = all(
        pairs.map(([key, item]) => {
          const k = encode(key, t.key)
          const v = encode(item, t.value)
          return k && v ? { key: k, value: v } : undefined
        })
      )
      return entries ? { kind: "map", entries } : undefined
    }
    if (value instanceof Set && t.kind === "set") {
      const elems = all(Array.from(value, (item) => encode(item, t.elem)))
      return elems ? { kind: "set", elems } : undefined
    }
    if (!value || typeof value !== "object" || value instanceof Map || value instanceof Set || t.kind !== "named") return undefined
    const declaration = instDecl(t, declarations)
    if (declaration?.kind === "record") {
      const members = fields(value, declaration.fields)
      return members ? { kind: "record", typeName: t.name, fields: members } : undefined
    }
    if (declaration?.kind === "datatype" && declaration.tagField) {
      const variant = declaration.variants.find((item) => item.tag === (value as Record<string, Value>)[declaration.tagField!])
      const args = variant && fields(value, variant.fields)
      return variant && args ? { kind: "datatypeCtor", ctorName: variant.name, args } : undefined
    }
    return undefined
  }

  const ids = new WeakMap<object, number>()
  let nextId = 0
  const shadow = (value: Value, shape: ReferenceShape): IrExpr | undefined => {
    if (shape.option && value == null) return absentMetadata(shape, value === null ? nullId : undefinedId)
    if (!value || typeof value !== "object") return undefined
    const id = ids.get(value) ?? nextId++
    ids.set(value, id)
    const form = shape.form
    let children: (IrExpr | undefined)[] = []
    if (form.kind === "record") {
      children = form.edges.map((edge) => shadow((value as Record<string, Value>)[edge.field], edge.shape))
    } else if (form.kind === "discriminated") {
      const record = value as Record<string, Value>
      const variant = form.variants.find((branch) => branch.tag === record[form.tagField])
      if (!variant) return undefined
      children = form.edges.map((edge) => (edge.constructors.includes(variant.name) ? shadow(record[edge.field], edge.shape) : absentMetadata(edge.shape, undefinedId)))
    } else if (form.kind === "tuple" && Array.isArray(value)) {
      children = form.edges.map((edge) => shadow(value[edge.position], edge.shape))
    } else if (form.kind === "array" && form.edge && Array.isArray(value)) {
      const items = all(Array.from(value, (item) => shadow(item, form.edge!.shape)))
      if (!items) return undefined
      children = [seq(items)]
    } else if (form.kind === "map" && form.edge) {
      const pairs = mapEntries(value)
      if (!pairs) return undefined
      const entries = all(
        pairs.map(([key, item]) => {
          const k = encode(key, form.key)
          const v = shadow(item, form.edge!.shape)
          return k && v ? { key: k, value: v } : undefined
        })
      )
      if (!entries) return undefined
      children = [{ kind: "map", entries }]
    }
    if (shape.orderSlot) {
      const pairs = mapEntries(value)
      if (!pairs || pairs.some(([key]) => typeof key !== "string")) return undefined
      const keys = Object.keys(Object.fromEntries(pairs as [string, Value][]))
      children = [...children, seq(keys.map((value) => ({ kind: "string", value })))]
    }
    const slots = all(children)
    return slots && slots.length === shape.slots.length ? metadataOf(shape, integer(id), slots) : undefined
  }

  const payloadArgs: IrExpr[] = []
  const metadataArgs: IrExpr[] = []
  for (const [i, param] of source.params.entries()) {
    const value = values[i]
    // Candidates satisfy the full source type. Encode the fields of the
    // lowered parameter, including any projection of an entry record.
    const wire = fn.params[i]
    if (!wire || wire.name !== param.name) return undefined
    const payload = encode(value, wire.type)
    if (!payload) return undefined
    payloadArgs.push(payload)
    const shape = shapeOf(wire.type)
    if (shape) {
      const metadata = shadow(value, shape)
      if (!metadata) return undefined
      metadataArgs.push(metadata)
    }
  }
  const args = [...payloadArgs, ...metadataArgs]
  if (args.length !== fn.params.length) return undefined
  const body: IrStmt[] = fn.params.map((param, i) => ({ kind: "varDecl", name: param.name, type: param.type, init: args[i]!, mutable: false }))
  for (const expr of fn.requires) body.push({ kind: "assert", expr })
  const witness: IrFunction = {
    name,
    dafnyName: name,
    params: [],
    typeParams: [],
    returnType: { kind: "prim", name: "unit" },
    requires: [],
    ensures: [],
    decreases: [],
    body,
    isMethod: true,
    isExtern: false,
    isRecursive: false,
    isPure: true,
    line: fn.line,
    filePath: fn.filePath,
    usesPrelude: fn.usesPrelude,
    hasContracts: true,
    trustNotes: [],
  }
  return { ...mod, functions: [...mod.functions.map((candidate) => ({ ...candidate, hasContracts: false })), witness] }
}
