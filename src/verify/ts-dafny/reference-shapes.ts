// Reference metadata runs beside payloads. An option shares its present value's ID.
import { instDecl } from "./lower-type-shapes"
import { resolveTypeAlias, substituteType, typeBindings } from "./lower-type-aliases"
import { hasSlotPayload } from "./slot-layout"
import type { IrExpr, IrField, IrType, IrTypeDecl, IrVariant } from "./types"

export const intType = { kind: "prim", name: "int", mathematical: true } as const
export const variable = (name: string): IrExpr => ({ kind: "var", name })
export const integer = (value: number): IrExpr => ({ kind: "int", value })
export const field = (target: IrExpr, name: string): IrExpr => ({ kind: "field", target, field: name })
export const index = (target: IrExpr, position: IrExpr): IrExpr => ({ kind: "index", target, index: position })
export const length = (target: IrExpr): IrExpr => ({ kind: "len", target })
export const item = (target: IrExpr, position: number, type: IrType): IrExpr => ({ kind: "tupleItem", target, position, type })
export const binary = (op: Extract<IrExpr, { kind: "binop" }>["op"], left: IrExpr, right: IrExpr): IrExpr => ({ kind: "binop", op, left, right })
export const allocationId = (counter: string): IrExpr => ({
  kind: "binop",
  op: "-",
  left: { kind: "binop", op: "*", left: integer(2), right: variable(counter), referenceId: true },
  right: integer(1),
  referenceId: true,
})
// Loop allocations use odd negative mathematical IDs. Neither the
// allocation arithmetic nor the parity check is JavaScript arithmetic.
export const dynamicAllocationTag = (tag: IrExpr): IrExpr => {
  const parity: IrExpr = { kind: "binop", op: "%", left: tag, right: integer(2), referenceId: true }
  return binary("&&", binary("<", tag, nullId), binary("!=", parity, integer(0)))
}
export const choose = (cond: IrExpr, thenExpr: IrExpr, elseExpr: IrExpr): IrExpr => ({ kind: "ternary", cond, thenExpr, elseExpr })
export const call = (name: string, ...args: IrExpr[]): IrExpr => ({ kind: "call", name, args })
export const seq = (elems: readonly IrExpr[]): IrExpr => ({ kind: "seq", elems })

type Option = Extract<IrType, { kind: "option" }>
type ReferenceEdge = { readonly slot: number; readonly shape: ReferenceShape }
type NamedEdge = ReferenceEdge & { readonly field: string }
type VariantEdge = NamedEdge & { readonly constructors: readonly string[] }
type TupleEdge = ReferenceEdge & { readonly position: number }
type ShapeForm =
  | { readonly kind: "record"; readonly edges: readonly NamedEdge[]; readonly fields: ReadonlyMap<string, IrType>; readonly ownFields: ReadonlyMap<string, IrField> }
  | { readonly kind: "discriminated"; readonly tagField: string; readonly variants: readonly IrVariant[]; readonly edges: readonly VariantEdge[] }
  | { readonly kind: "tuple"; readonly edges: readonly TupleEdge[]; readonly elems: readonly IrType[] }
  | { readonly kind: "array"; readonly elem: IrType; readonly edge?: ReferenceEdge }
  | { readonly kind: "map"; readonly key: IrType; readonly value: IrType; readonly edge?: ReferenceEdge }
  | { readonly kind: "set" }
  | { readonly kind: "opaque" }

export interface ReferenceShape {
  readonly type: IrType
  readonly key: string
  readonly option?: Option
  readonly metadata: IrType
  readonly slots: readonly IrType[]
  readonly orderSlot?: number
  readonly unmodeledChildren: boolean
  readonly noCollectionReads?: true
  readonly form: ShapeForm
}

export const undefinedId = integer(-1)
export const nullId = integer(-2)
export const variant = (target: IrExpr, ctorName: string): IrExpr => ({ kind: "isVariant", target, ctorName })
/** A destructor may be used only on the constructor branches where it exists. */
export const variantFieldGuard = (receiver: IrExpr, constructors: readonly string[]): IrExpr =>
  constructors.map((ctor) => variant(receiver, ctor)).reduce((a, b) => binary("||", a, b))

// A slot and its payload share one reference token. A hole and an own
// undefined property both have the undefined token. The outer option
// still distinguishes the keys for property-sensitive operations.
const nested = (shape: ReferenceShape): boolean => !!shape.option && hasSlotPayload(shape.option)
export const presentReference = (shape: ReferenceShape, value: IrExpr): IrExpr =>
  nested(shape) ? binary("&&", variant(value, "Some"), variant(field(value, "value"), "Some")) : variant(value, "Some")
export const undefinedReference = (shape: ReferenceShape, value: IrExpr): IrExpr =>
  nested(shape) ? binary("||", variant(value, "None"), binary("&&", variant(value, "Some"), variant(field(value, "value"), "None"))) : variant(value, "None")
export const presentValue = (shape: ReferenceShape, value: IrExpr): IrExpr => (nested(shape) ? field(field(value, "value"), "value") : shape.option ? field(value, "value") : value)
export const wrapPresent = (shape: ReferenceShape, value: IrExpr): IrExpr => (nested(shape) ? call("Some", call("Some", value)) : call("Some", value))
export const inBounds = (s: IrExpr, i: IrExpr): IrExpr => binary("&&", binary("<=", integer(0), i), binary("<", i, length(s)))

const asSequence = (elem: IrType): IrType => ({ kind: "seq", elem })
const payloadKey = (type: IrType): string => JSON.stringify(type)

// The payload and shadow map must use the same JavaScript key equivalence.
// Number keys use SameValueZero throughout the order and Float64
// translations (order-map-keys). Object keys still require reference identity.
export const hasScalarKeyEquality = (type: IrType, decls: ReadonlyMap<string, IrTypeDecl> | undefined): boolean => {
  const key = resolveTypeAlias(type, decls)
  return (
    key.kind === "literal" ||
    (key.kind === "prim" && (key.name === "string" || key.name === "bool" || key.name === "int" || key.name === "real" || key.runtime === "bigint" || key.mathematical === true))
  )
}

// A native Map/Set write cannot change any projection of a graph of
// records, tuples and sequences lacking a collection or a size projection.
// Check each reachable declaration. Close recursive edges at the same
// instantiation only. Opaque and polymorphically recursive edges fail closed.
const noCollectionReads = (type: IrType, decls: ReadonlyMap<string, IrTypeDecl>) => {
  const seen = new Map<string, string>()
  const closed = (node: IrType): boolean => {
    const current = resolveTypeAlias(node, decls)
    switch (current.kind) {
      case "literal":
      case "prim":
        return true
      case "option":
        return current.absentOnly === true || closed(current.inner)
      case "seq":
        return closed(current.elem)
      case "tuple":
        return current.elems.every(closed)
      case "named": {
        const args = payloadKey(current)
        if (seen.has(current.name)) return seen.get(current.name) === args
        seen.set(current.name, args)
        const decl = instDecl(current, decls)
        const fields = (items: readonly IrField[]) => items.every((f) => f.name !== "size" && closed(f.type))
        if (decl?.kind === "record") return fields(decl.fields)
        return decl?.kind === "datatype" && decl.tagField !== "size" && decl.variants.every((v) => fields(v.fields))
      }
      default:
        return false
    }
  }
  return closed(type)
}

export const createReferenceShapes = (decls: ReadonlyMap<string, IrTypeDecl> | undefined, trackKeyOrder = false, primitiveTypeParams?: ReadonlySet<string>) => {
  const resolve = (type: IrType): IrType => resolveTypeAlias(type, decls)
  const maybeUnmodeled = (type: IrType): boolean => {
    const value = resolve(type)
    if (value.kind === "option") return !value.absentOnly && maybeUnmodeled(value.inner)
    if (value.kind === "named" && primitiveTypeParams?.has(value.name)) return false
    return value.kind !== "prim" && value.kind !== "literal"
  }

  const inspect = (valueType: IrType, seen: ReadonlySet<string>): ReferenceShape | undefined => {
    const resolved = resolve(valueType)
    const option = resolved.kind === "option" ? resolved : undefined
    if (option?.absentOnly) return undefined
    const type = option ? resolve(hasSlotPayload(option) ? option.inner.inner : option.inner) : resolved
    const key = payloadKey(type)
    const visitKey = type.kind === "named" ? `record:${type.name}` : key
    const innerSeen = new Set(seen).add(visitKey)
    const slots: IrType[] = []
    const mapKey = type.kind === "map" ? resolve(type.key) : undefined
    const ordered = trackKeyOrder && mapKey?.kind === "prim" && mapKey.name === "string"
    let unmodeledChildren = false
    const child = (childType: IrType, wrap = (metadata: IrType) => metadata): ReferenceEdge | undefined => {
      const shape = inspect(childType, innerSeen)
      if (!shape) {
        unmodeledChildren ||= maybeUnmodeled(childType)
        return undefined
      }
      slots.push(wrap(shape.metadata))
      return { slot: slots.length, shape }
    }
    let form: ShapeForm
    if (seen.has(visitKey)) {
      form = { kind: "opaque" }
      unmodeledChildren = true
    } else if (type.kind === "seq") {
      const edge = child(type.elem, asSequence)
      form = { kind: "array", elem: type.elem, ...(edge ? { edge } : {}) }
    } else if (type.kind === "tuple") {
      const edges = type.elems.flatMap((elem, position) => {
        const edge = child(elem)
        return edge ? [{ ...edge, position }] : []
      })
      form = { kind: "tuple", edges, elems: type.elems }
    } else if (type.kind === "map" && (!type.objectProperties || ordered) && hasScalarKeyEquality(type.key, decls)) {
      const edge = child(type.value, (metadata) => ({ kind: "map", key: type.key, value: metadata }))
      form = { kind: "map", key: type.key, value: type.value, ...(edge ? { edge } : {}) }
    } else if (type.kind === "set" && hasScalarKeyEquality(type.elem, decls)) {
      form = { kind: "set" }
    } else if (type.kind === "map" || type.kind === "set") {
      form = { kind: "opaque" }
      unmodeledChildren = type.kind === "set" ? maybeUnmodeled(type.elem) : maybeUnmodeled(type.key) || maybeUnmodeled(type.value)
    } else if (type.kind === "named") {
      const decl = decls?.get(type.name)
      if (decl?.kind === "record") {
        const bindings = typeBindings(decl.typeParams, type.typeArgs)
        if (bindings === undefined) {
          form = { kind: "opaque" }
          unmodeledChildren = true
        } else {
          const fields = new Map(decl.fields.map((prop) => [prop.name, substituteType(prop.type, bindings)]))
          const ownFields = new Map(decl.fields.flatMap((prop) => (prop.ownKey === undefined ? [] : [[prop.ownKey, prop] as const])))
          const edges = [...fields].flatMap(([name, prop]) => {
            const edge = child(prop)
            return edge ? [{ ...edge, field: name }] : []
          })
          form = { kind: "record", fields, edges, ownFields }
        }
      } else if (decl?.kind === "datatype" && decl.tagField !== undefined) {
        const bindings = typeBindings(decl.typeParams, type.typeArgs)
        if (bindings === undefined) {
          form = { kind: "opaque" }
          unmodeledChildren = true
        } else {
          const variants = decl.variants.map((branch) => ({
            ...branch,
            fields: branch.fields.map((field) => ({ ...field, type: substituteType(field.type, bindings) })),
          }))
          const groups = Map.groupBy(
            variants.flatMap((branch) => branch.fields.map((field) => ({ field, ctor: branch.name }))),
            ({ field }) => field.name
          )
          const edges = [...groups].flatMap(([field, owners]) => {
            const edge = child(owners[0]!.field.type)
            return edge ? [{ ...edge, field, constructors: owners.map(({ ctor }) => ctor) }] : []
          })
          form = { kind: "discriminated", tagField: decl.tagField, variants, edges }
        }
      } else return undefined
    } else {
      return undefined
    }
    const orderSlot = ordered && form.kind === "map" ? slots.push(asSequence({ kind: "prim", name: "string" })) : undefined
    return {
      type,
      ...(orderSlot ? { orderSlot } : {}),
      key,
      ...(option ? { option } : {}),
      form,
      slots,
      unmodeledChildren,
      ...(unmodeledChildren && decls && noCollectionReads(type, decls) ? { noCollectionReads: true as const } : {}),
      metadata: slots.length ? { kind: "tuple", elems: [intType, ...slots] } : intType,
    }
  }
  const cache = new Map<string, ReferenceShape | undefined>()
  const shapeOf = (type: IrType): ReferenceShape | undefined => {
    const key = payloadKey(type)
    if (!cache.has(key)) cache.set(key, inspect(type, new Set()))
    return cache.get(key)
  }
  return { shapeOf, resolve, maybeUnmodeled }
}

export const tagOf = (shape: ReferenceShape, metadata: IrExpr): IrExpr => {
  if (shape.slots.length === 0) return metadata
  return metadata.kind === "tuple" ? metadata.elems[0]! : item(metadata, 0, intType)
}

export const slotOf = (shape: ReferenceShape, metadata: IrExpr, slot: number): IrExpr =>
  metadata.kind === "tuple" ? metadata.elems[slot]! : item(metadata, slot, shape.slots[slot - 1]!)

export const metadataOf = (shape: ReferenceShape, tag: IrExpr, children: readonly IrExpr[]): IrExpr => (shape.slots.length ? { kind: "tuple", elems: [tag, ...children] } : tag)

export const absentMetadata = (shape: ReferenceShape, tag: IrExpr): IrExpr => {
  const form = shape.form
  if (form.kind === "array" && form.edge) return metadataOf(shape, tag, [seq([])])
  if (form.kind === "map") return metadataOf(shape, tag, [...(form.edge ? [{ kind: "map" as const, entries: [] }] : []), ...(shape.orderSlot ? [seq([])] : [])])
  const children = form.kind === "record" || form.kind === "tuple" || form.kind === "discriminated" ? form.edges.map((edge) => absentMetadata(edge.shape, undefinedId)) : []
  return metadataOf(shape, tag, children)
}

export const sameView = (a: ReferenceShape, b: ReferenceShape): boolean => a.key === b.key && payloadKey(a.metadata) === payloadKey(b.metadata)

export interface Snapshot {
  readonly value: IrExpr
  readonly metadata: IrExpr
  readonly shape: ReferenceShape
  readonly origin?: "entry" | "fresh"
  readonly ready?: string
  readonly frozen?: true
}
