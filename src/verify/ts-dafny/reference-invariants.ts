// Input identities agree with both the contents and outgoing edges of an alias.
import { owned, readOwnFlag } from "./record-own-properties"
import {
  absentMetadata,
  binary,
  choose,
  field,
  inBounds,
  index,
  integer,
  intType,
  item,
  length,
  nullId,
  presentReference,
  presentValue,
  sameView,
  slotOf,
  tagOf,
  undefinedId,
  undefinedReference,
  variable,
  variantFieldGuard,
  type Snapshot,
} from "./reference-shapes"
import type { IrExpr, IrType } from "./types"

type Binder = { readonly name: string; readonly type: IrType }
type InputDomain = true | { readonly mapValueReads: ReadonlySet<string>; readonly orderReads: ReadonlySet<string> }

type QuantifiedSite = {
  readonly snapshot: Snapshot
  readonly guards: readonly IrExpr[]
  readonly bindings: readonly Binder[]
}

export interface ReferenceTagSite {
  readonly tag: IrExpr
  readonly constrain: (condition: IrExpr) => IrExpr
}

const and = (operands: readonly IrExpr[]): IrExpr => operands.reduce((left, right) => binary("&&", left, right))
const primitiveElements = (type: IrType): boolean =>
  type.kind === "option" ? primitiveElements(type.inner) : type.kind === "literal" || (type.kind === "prim" && type.name !== "unit")
const guarded = (guards: readonly IrExpr[], body: IrExpr): IrExpr => (guards.length ? binary("==>", and(guards), body) : body)
const forall = (bindings: readonly Binder[], guards: readonly IrExpr[], body: IrExpr): IrExpr => {
  const expr = guarded(guards, body)
  return bindings.length ? { kind: "quant", quantifier: "forall", vars: bindings, body: expr } : expr
}

const sharedContents = (left: Snapshot, right: Snapshot): IrExpr[] => {
  if (sameView(left.shape, right.shape)) {
    return [binary("==", left.value, right.value), ...(left.shape.slots.length ? [binary("==", left.metadata, right.metadata)] : [])]
  }
  const a = left.shape.form
  const b = right.shape.form
  if (a.kind !== "record" || b.kind !== "record") return []
  const ownA = new Set([...a.ownFields.values()].map(({ name }) => name))
  const ownB = new Set([...b.ownFields.values()].map(({ name }) => name))
  return [...a.fields].flatMap(([name, type]) => {
    if (!b.fields.has(name) || ownA.has(name) || ownB.has(name)) return []
    const af = a.ownFields.get(name)
    const bf = b.ownFields.get(name)
    const presence = af || bf ? [binary("==", af ? readOwnFlag(left.value, af) : owned, bf ? readOwnFlag(right.value, bf) : owned)] : []
    if (JSON.stringify(type) !== JSON.stringify(b.fields.get(name))) return presence
    const contents = binary("==", field(left.value, name), field(right.value, name))
    const k = a.edges.find((edge) => edge.field === name)
    const j = b.edges.find((edge) => edge.field === name)
    return k && j && sameView(k.shape, j.shape)
      ? [...presence, contents, binary("==", slotOf(left.shape, left.metadata, k.slot), slotOf(right.shape, right.metadata, j.slot))]
      : [...presence, contents]
  })
}

const inspect = (
  node: Snapshot,
  bindings: readonly Binder[],
  guards: readonly IrExpr[],
  fresh: () => string,
  input: false | InputDomain,
  conditions: IrExpr[],
  sites: QuantifiedSite[],
  allocationFloor?: IrExpr
): void => {
  const { shape, value, metadata } = node
  const tag = tagOf(shape, metadata)
  const objectTag = input ? binary(">=", tag, integer(0)) : binary("&&", binary("!=", tag, undefinedId), binary("!=", tag, nullId))
  const presentGuard = presentReference(shape, value)
  const unwrapped = presentValue(shape, value)
  if (shape.option) {
    const expected = choose(undefinedReference(shape, value), absentMetadata(shape, undefinedId), absentMetadata(shape, nullId))
    conditions.push(forall(bindings, guards, choose(presentGuard, objectTag, binary("==", metadata, expected))))
  } else {
    conditions.push(forall(bindings, guards, objectTag))
  }

  const present = shape.option ? [...guards, presentGuard] : guards
  if (shape.orderSlot && (typeof input !== "object" || input.orderReads.has(shape.key))) {
    const keys = slotOf(shape, metadata, shape.orderSlot)
    conditions.push(forall(bindings, present, { kind: "call", name: "SpKeySnapshot", args: [unwrapped, keys], returnType: { kind: "prim", name: "bool" } }))
  }
  if (allocationFloor) {
    const dynamic = binary("&&", binary("<", tag, nullId), binary("!=", binary("%", tag, integer(2)), integer(0)))
    conditions.push(forall(bindings, [...present, dynamic], binary(">=", tag, allocationFloor)))
  }
  sites.push({ snapshot: { ...node, value: unwrapped }, guards: present, bindings })
  const form = shape.form
  if (form.kind === "record" || form.kind === "tuple") {
    for (const edge of form.edges) {
      const val = "field" in edge ? field(unwrapped, edge.field) : item(unwrapped, edge.position, form.kind === "tuple" ? form.elems[edge.position]! : edge.shape.type)
      inspect({ shape: edge.shape, value: val, metadata: slotOf(shape, metadata, edge.slot) }, bindings, present, fresh, input, conditions, sites, allocationFloor)
    }
  } else if (form.kind === "discriminated") {
    for (const edge of form.edges) {
      const child = slotOf(shape, metadata, edge.slot)
      const active = variantFieldGuard(unwrapped, edge.constructors)
      const onBranch = edge.constructors.length === form.variants.length ? present : [...present, active]
      if (onBranch !== present) {
        const inactive = { kind: "unop", op: "!", expr: active } as const
        conditions.push(forall(bindings, [...present, inactive], binary("==", child, absentMetadata(edge.shape, undefinedId))))
      }
      inspect({ shape: edge.shape, value: field(unwrapped, edge.field), metadata: child }, bindings, onBranch, fresh, input, conditions, sites, allocationFloor)
    }
  } else if (form.kind === "array" && form.edge) {
    const items = slotOf(shape, metadata, form.edge.slot)
    const name = fresh()
    const idx = variable(name)
    conditions.push(forall(bindings, present, binary("==", length(items), length(unwrapped))))
    // A child array with only primitive elements cannot be its parent.
    // Otherwise this same occupied key in the child would hold an array.
    // Siblings can still alias, and no distinction follows from a hole.
    const child = form.edge.shape
    if (input && child.form.kind === "array" && primitiveElements(child.form.elem)) {
      const active = [...present, inBounds(unwrapped, idx)]
      if (child.option) active.push(presentReference(child, index(unwrapped, idx)))
      conditions.push(forall([...bindings, { name, type: intType }], active, binary("!=", tag, tagOf(child, index(items, idx)))))
    }
    inspect(
      { shape: form.edge.shape, value: index(unwrapped, idx), metadata: index(items, idx) },
      [...bindings, { name, type: intType }],
      [...present, inBounds(unwrapped, idx)],
      fresh,
      input,
      conditions,
      sites,
      allocationFloor
    )
  } else if (form.kind === "map" && form.edge) {
    const items = slotOf(shape, metadata, form.edge.slot)
    const name = fresh()
    const key = variable(name)
    conditions.push(forall(bindings, present, binary("==", field(items, "Keys"), field(unwrapped, "Keys"))))
    // Enumeration observes the key order and domain. If no value identity
    // is read, quantify over arbitrary child shadows. This is a stronger
    // obligation and leaves every source value refinement in place.
    if (typeof input === "object" && shape.orderSlot && !input.mapValueReads.has(shape.key)) return
    inspect(
      { shape: form.edge.shape, value: index(unwrapped, key), metadata: index(items, key) },
      [...bindings, { name, type: form.key }],
      [...present, binary("in", key, unwrapped)],
      fresh,
      input,
      conditions,
      sites,
      allocationFloor
    )
  }
}

export const referenceShapeInvariants = (
  snapshots: readonly Snapshot[],
  fresh: () => string,
  options: {
    readonly input?: InputDomain
    readonly aliasRelations?: boolean
    readonly allocationFloor?: IrExpr | undefined
    readonly tagSites?: ReferenceTagSite[]
  } = {}
): IrExpr[] => {
  const { input = false, aliasRelations = input === true, allocationFloor, tagSites } = options
  const out: IrExpr[] = []
  const left: QuantifiedSite[] = []
  for (const snapshot of snapshots) inspect(snapshot, [], snapshot.ready ? [variable(snapshot.ready)] : [], fresh, input, out, left, allocationFloor)
  if (tagSites) {
    for (const site of left) {
      const tag = tagOf(site.snapshot.shape, site.snapshot.metadata)
      tagSites.push({ tag, constrain: (condition) => forall(site.bindings, site.guards, condition) })
    }
  }
  if (!aliasRelations) return out

  // Independent bound indices include pairs within a single sequence.
  const right: QuantifiedSite[] = []
  for (const snapshot of snapshots) inspect(snapshot, [], [], fresh, input, [], right)
  for (const [i, a] of left.entries()) {
    const l = a.snapshot
    for (const [j, b] of right.entries()) {
      if (j < i || (j === i && a.bindings.length === 0)) continue
      const r = b.snapshot
      const contents = sharedContents(l, r)
      if (contents.length === 0) continue
      const sameTag = binary("==", tagOf(l.shape, l.metadata), tagOf(r.shape, r.metadata))
      out.push(forall([...a.bindings, ...b.bindings], [...a.guards, ...b.guards, sameTag], and(contents)))
    }
  }
  return out
}
