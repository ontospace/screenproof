// Propagate an in-place write to each live view whose symbolic ID matches the
// receiver, including edge projections. Construct updates from the old snapshot.
import { owned, ownProperty, readOwnFlag } from "./record-own-properties"
import {
  binary,
  choose,
  field,
  inBounds,
  index,
  item,
  length,
  metadataOf,
  presentReference,
  presentValue,
  sameView,
  slotOf,
  tagOf,
  variable,
  variant,
  variantFieldGuard,
  wrapPresent,
  type Snapshot,
} from "./reference-shapes"
import type { IrExpr, IrType } from "./types"

export type HeapWrite = {
  readonly receiver: Snapshot
  readonly updated: Snapshot
  readonly fields?: readonly string[]
}
type Delta = { readonly value?: IrExpr; readonly metadata?: IrExpr; readonly disjoint?: readonly IrExpr[] }
type Replacement = Delta & { readonly incompatible?: true }

const sameVariable = (a: IrExpr, b: IrExpr): boolean => a.kind === "var" && b.kind === "var" && a.name === b.name
const typeEqual = (a: IrType, b: IrType): boolean => JSON.stringify(a) === JSON.stringify(b)
const arrayProperty = (name: string): boolean => name === "length" || /^(?:0|[1-9][0-9]*)$/.test(name)

export const propagateHeapWrite = (peer: Snapshot, write: HeapWrite, fresh: () => string, fail: (reason: string) => void): Delta => {
  const patch = (view: Snapshot): Delta => {
    const { shape, value, metadata } = view
    const values = presentValue(shape, value)
    const structural: Snapshot = { ...view, value: values }
    const nested = patchChildren(structural)
    const own = replaceReceiver(structural)
    const isAlias = binary("==", tagOf(shape, metadata), tagOf(write.receiver.shape, write.receiver.metadata))
    const knownAlias = sameVariable(values, write.receiver.value)
    const update = (change: IrExpr | undefined, child: IrExpr | undefined, before: IrExpr): IrExpr | undefined =>
      change ? (knownAlias ? change : choose(isAlias, change, child ?? before)) : child
    const nextValue = update(own.value, nested.value, values)
    const nextMeta = update(own.metadata, nested.metadata, metadata)
    const present = presentReference(shape, value)
    const disjoint = [...(nested.disjoint ?? []), ...(own.incompatible ? [binary("!=", tagOf(shape, metadata), tagOf(write.receiver.shape, write.receiver.metadata))] : [])]
    return {
      ...(nextValue ? { value: shape.option ? choose(present, wrapPresent(shape, nextValue), value) : nextValue } : {}),
      ...(nextMeta ? { metadata: shape.option ? choose(present, nextMeta, metadata) : nextMeta } : {}),
      ...(disjoint.length ? { disjoint: shape.option ? disjoint.map((check) => binary("==>", present, check)) : disjoint } : {}),
    }
  }

  const replaceReceiver = (view: Snapshot): Replacement => {
    const { receiver, updated, fields: written } = write
    if (view.origin && receiver.origin && view.origin !== receiver.origin) return {}
    if (sameView(view.shape, receiver.shape)) {
      return { value: updated.value, ...(updated.metadata === receiver.metadata ? {} : { metadata: updated.metadata }) }
    }
    const storage = receiver.shape.form.kind
    if (storage === "map" || storage === "set") {
      // Native edits affect the internal collection and its size accessor.
      // A different view of the same object may observe either of these.
      const other = view.shape.type
      const sameStorage = storage === "map" ? other.kind === "map" && !other.objectProperties : other.kind === "set"
      const peerForm = view.shape.form
      const sizeView =
        peerForm.kind === "record"
          ? peerForm.fields.has("size")
          : peerForm.kind === "discriminated" && (peerForm.tagField === "size" || peerForm.variants.some((v) => v.fields.some((f) => f.name === "size")))
      return sameStorage || sizeView ? { incompatible: true } : {}
    }
    const form = view.shape.form
    if (form.kind === "record" && written) {
      const base = receiver.shape.form
      const ownSelectors = new Set([...form.ownFields.values()].map((selector) => selector.name))
      const fields = written.filter((name) => form.fields.has(name) && !ownSelectors.has(name))
      if (fields.length === 0) return {}
      if (base.kind !== "record" || fields.some((name) => !typeEqual(form.fields.get(name)!, base.fields.get(name)!))) {
        return { incompatible: true }
      }
      const metadata = form.edges.map((edge) => {
        if (!fields.includes(edge.field)) return slotOf(view.shape, view.metadata, edge.slot)
        const other = base.edges.find((candidate) => candidate.field === edge.field && sameView(edge.shape, candidate.shape))
        return other ? slotOf(receiver.shape, updated.metadata, other.slot) : undefined
      })
      if (!metadata.every((edge): edge is IrExpr => edge !== undefined)) return { incompatible: true }
      const updates = fields.flatMap((name) => {
        const target = form.ownFields.get(name)
        const source = base.ownFields.get(name)
        const payload = { name, value: field(updated.value, name) }
        return target ? [payload, ownProperty(target, source ? readOwnFlag(updated.value, source) : owned)] : [payload]
      })
      const record: IrExpr = { kind: "recordUpdate", base: view.value, updates }
      return { value: record, ...(form.edges.some((edge) => fields.includes(edge.field)) ? { metadata: metadataOf(view.shape, tagOf(view.shape, view.metadata), metadata) } : {}) }
    }

    if (form.kind === "discriminated" && written?.every((name) => name !== form.tagField && !form.variants.some((branch) => branch.fields.some((field) => field.name === name))))
      return {}
    if ((form.kind === "array" || form.kind === "tuple") && written?.every((name) => !arrayProperty(name))) return {}
    if (form.kind === "record" && !written && [...form.fields.keys()].every((name) => !arrayProperty(name))) return {}
    if (view.shape.type.kind === "set" || (view.shape.type.kind === "map" && !view.shape.type.objectProperties)) return {}
    // Different typed views may still name the same JavaScript object. Leave
    // its other views alone only after the verifier proves different IDs.
    return { incompatible: true }
  }

  const patchChildren = (view: Snapshot): Delta => {
    const { shape, value, metadata } = view
    const form = shape.form
    const storage = write.receiver.shape.form.kind
    if (shape.noCollectionReads && (storage === "map" || storage === "set")) return {}
    if (shape.unmodeledChildren && write.receiver.origin !== "fresh") {
      fail("A reference update can reach an unmodeled reference edge of a recursive or opaque value.")
    }
    if (form.kind === "record" || form.kind === "tuple") {
      const updated = form.edges.map((edge) => {
        const val = "field" in edge ? field(value, edge.field) : item(value, edge.position, form.kind === "tuple" ? form.elems[edge.position]! : edge.shape.type)
        const prior = slotOf(shape, metadata, edge.slot)
        return { edge, prior, delta: patch({ shape: edge.shape, value: val, metadata: prior }) }
      })
      const changed = updated.some(({ delta }) => delta.metadata !== undefined)
      const nextMeta = changed
        ? metadataOf(
            shape,
            tagOf(shape, metadata),
            updated.map(({ delta, prior }) => delta.metadata ?? prior)
          )
        : undefined
      let nextValue: IrExpr | undefined
      if (form.kind === "record") {
        const updates = updated.flatMap(({ edge, delta }) => ("field" in edge && delta.value ? [{ name: edge.field, value: delta.value }] : []))
        if (updates.length) nextValue = { kind: "recordUpdate", base: value, updates }
      } else if (updated.some(({ delta }) => delta.value !== undefined)) {
        const elems = form.elems.map((type, position) => updated.find(({ edge }) => "position" in edge && edge.position === position)?.delta.value ?? item(value, position, type))
        nextValue = { kind: "tuple", elems }
      }
      const disjoint = updated.flatMap(({ delta }) => delta.disjoint ?? [])
      return { ...(nextValue ? { value: nextValue } : {}), ...(nextMeta ? { metadata: nextMeta } : {}), ...(disjoint.length ? { disjoint } : {}) }
    }
    if (form.kind === "discriminated") {
      const children = new Map(
        form.edges.map((edge) => {
          const prior = slotOf(shape, metadata, edge.slot)
          const active = variantFieldGuard(value, edge.constructors)
          return [edge.field, { active, prior, delta: patch({ shape: edge.shape, value: field(value, edge.field), metadata: prior }) }]
        })
      )
      const changed = [...children.values()]
      const nextValue = changed.some(({ delta }) => delta.value)
        ? form.variants.reduceRight<IrExpr>((otherwise, branch) => {
            if (!branch.fields.some(({ name }) => children.get(name)?.delta.value)) return otherwise
            const args = branch.fields.map(({ name }) => ({ name, value: children.get(name)?.delta.value ?? field(value, name) }))
            const updated: IrExpr = { kind: "datatypeCtor", ctorName: branch.name, args }
            return choose(variant(value, branch.name), updated, otherwise)
          }, value)
        : undefined
      const nextMeta = changed.some(({ delta }) => delta.metadata)
        ? metadataOf(
            shape,
            tagOf(shape, metadata),
            changed.map(({ active, prior, delta }) => (delta.metadata ? choose(active, delta.metadata, prior) : prior))
          )
        : undefined
      const disjoint = changed.flatMap(({ active, delta }) => (delta.disjoint ?? []).map((check) => binary("==>", active, check)))
      return { ...(nextValue ? { value: nextValue } : {}), ...(nextMeta ? { metadata: nextMeta } : {}), ...(disjoint.length ? { disjoint } : {}) }
    }
    if (form.kind === "array" && form.edge) {
      const { edge } = form
      const name = fresh()
      const idx = variable(name)
      const children = slotOf(shape, metadata, edge.slot)
      const child = patch({ shape: edge.shape, value: index(value, idx), metadata: index(children, idx) })
      const sequence = (body: IrExpr, elemType: IrType): IrExpr => ({ kind: "seqInit", len: length(value), name, guard: inBounds(value, idx), body, elemType })
      const disjoint = child.disjoint?.map((check): IrExpr => ({
        kind: "quant",
        quantifier: "forall",
        vars: [{ name, type: { kind: "prim", name: "int" } }],
        body: binary("==>", inBounds(value, idx), check),
      }))
      return {
        ...(child.value ? { value: sequence(child.value, form.elem) } : {}),
        ...(child.metadata ? { metadata: metadataOf(shape, tagOf(shape, metadata), [sequence(child.metadata, edge.shape.metadata)]) } : {}),
        ...(disjoint?.length ? { disjoint } : {}),
      }
    }
    if (form.kind === "map" && form.edge) {
      const { edge } = form
      const name = fresh()
      const key = variable(name)
      const children = slotOf(shape, metadata, edge.slot)
      const child = patch({ shape: edge.shape, value: index(value, key), metadata: index(children, key) })
      const map = (body: IrExpr, valueType: IrType): IrExpr => ({ kind: "mapInit", target: value, name, keyType: form.key, body, valueType })
      const disjoint = child.disjoint?.map((check): IrExpr => ({
        kind: "quant",
        quantifier: "forall",
        vars: [{ name, type: form.key }],
        body: binary("==>", binary("in", key, value), check),
      }))
      return {
        ...(child.value ? { value: map(child.value, form.value) } : {}),
        ...(child.metadata
          ? {
              metadata: metadataOf(shape, tagOf(shape, metadata), [
                map(child.metadata, edge.shape.metadata),
                ...(shape.orderSlot ? [slotOf(shape, metadata, shape.orderSlot)] : []),
              ]),
            }
          : {}),
        ...(disjoint?.length ? { disjoint } : {}),
      }
    }
    return {}
  }

  return patch(peer)
}
