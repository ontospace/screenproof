import type { ExprLowerCtx } from "./lower-expr"
import { resolveTypeAlias } from "./lower-type-aliases"
import { modelTypeRefinements } from "./lower-type-refinements"
import { functionExpressions, visitDistinctExpressions } from "./reference-call-ir"
import { binary, choose, field, metadataOf, sameView, slotOf, tagOf, variable, type ReferenceShape, type Snapshot } from "./reference-shapes"
import type { IrCallFrame, IrExpr, IrFunction, IrParam, IrStmt, IrType } from "./types"

// A method can transfer the whole state of a single reachable scalar Map.
// The identity pass checks every expanded write and rejects any other effect.
export const withRecursiveFrame = (fn: IrFunction, ctx: ExprLowerCtx): IrFunction => {
  if (!fn.isRecursive || fn.decreases.length !== 1 || fn.typeParams.length || fn.exceptional || !ctx.typeEnv) return fn
  const metric = fn.decreases[0]!
  if (
    metric.kind !== "binop" ||
    metric.op !== "-" ||
    metric.left.kind !== "len" ||
    metric.left.target.kind !== "var" ||
    metric.right.kind !== "field" ||
    metric.right.target.kind !== "var"
  )
    return fn
  const seq = metric.left.target.name
  const owner = metric.right.target.name,
    cursor = metric.right.field
  const type = fn.params.find((p) => p.name === owner)?.type
  if (!type || type.kind !== "named" || type.typeArgs?.length || fn.returnType.kind !== "named" || type.name !== fn.returnType.name) return fn
  const data = ctx.typeDecls?.get(type.name)
  if (data?.kind !== "record" || data.typeParams.length) return fn
  const position = data.fields.find((f) => f.name === cursor)?.type
  if (position?.kind !== "prim" || position.name !== "int" || position.runtime || !fn.params.some((p) => p.name === seq && p.type.kind === "seq")) return fn
  const maps = data.fields.filter((f) => f.type.kind === "map")
  const map = maps[0]
  if (maps.length !== 1 || !map || map.type.kind !== "map" || map.type.objectProperties || map.optional) return fn
  const scalar = (t: IrType) => {
    const real = resolveTypeAlias(t, ctx.typeDecls)
    return real.kind === "prim" || real.kind === "literal"
  }
  if (!scalar(map.type.key) || !scalar(map.type.value)) return fn
  const seen = new Set<string>()
  const immutable = (t: IrType): boolean => {
    if (scalar(t)) return true
    if (t.kind === "seq") return immutable(t.elem)
    if (t.kind === "option") return immutable(t.inner)
    if (t.kind !== "named" || t.typeArgs?.length || t.name === type.name) return false
    if (seen.has(t.name)) return true
    const decl = ctx.typeDecls?.get(t.name)
    seen.add(t.name)
    return decl?.kind === "record" && !decl.typeParams.length && decl.fields.every((f) => immutable(f.type))
  }
  if (!fn.params.every((p) => p.name === owner || immutable(p.type)) || !data.fields.every((f) => f === map || immutable(f.type))) return fn
  return { ...fn, recursiveMap: { owner, cursor, map: map.name } }
}

type Fresh = (prefix: string) => string
type Shape = (t: IrType) => ReferenceShape | undefined

// Emit a real recursive method call. The body and all user clauses remain in
// the same verification unit. Reapply its returned Map to each live alias.
export const mapInvocation = (fn: IrFunction, names: ReadonlyMap<string, string>, fresh: Fresh, shapeOf: Shape, supplied: IrStmt[], name: string, recursive: boolean) => {
  const { owner, cursor, map } = fn.recursiveMap!
  const argument = names.get(owner)!
  const resultShape = shapeOf(fn.returnType)
  if (!resultShape) return undefined
  const effects: IrParam[] = [{ name: fresh("spResultShadow"), type: resultShape.metadata }]
  let post: string | undefined
  let postMetadata: string | undefined
  for (const param of fn.params) {
    const shape = shapeOf(param.type)
    if (!shape) continue
    const data = fresh("spAfter")
    const metadata = fresh("spShadow")
    if (param.name === owner) {
      post = data
      postMetadata = metadata
    }
    effects.push({ name: data, type: param.type }, { name: metadata, type: shape.metadata })
  }
  if (!post || !postMetadata) return undefined
  // A fractional cursor may take a non-recursive path. On every recursive
  // edge prove that both source measures use exact integer arithmetic.
  if (recursive) for (const id of [owner, argument]) supplied.push({ kind: "assert", expr: { kind: "call", name: "IsSafeInt", args: [field(variable(id), cursor)] } })
  const init: IrExpr = { kind: "call", name: fn.dafnyName, args: fn.params.map((p) => variable(names.get(p.name)!)) }
  supplied.push(
    { kind: "varDecl", name, type: fn.returnType, mutable: true, init, effects, mapResult: { field: map, receiver: argument, postMetadata } },
    { kind: "assign", target: argument, referenceTarget: field(variable(argument), map), mutatesReference: "map-effect", value: field(variable(post), map) }
  )
  return { steps: supplied, value: variable(name) }
}

const mapSlot = (shape: ReferenceShape, name: string) =>
  shape.form.kind === "record" ? shape.form.edges.find((e) => e.field === name && e.shape.form.kind === "map" && !e.shape.slots.length)?.slot : undefined

// Crossing an outlined helper loses its local bindings. Give the checker
// the actual outer owner, argument and result names, including their shadows.
export const mapFrameAlias = (owner: Snapshot | undefined, map: string | undefined, frame: IrCallFrame, refs: ReadonlyMap<string, Snapshot>): IrCallFrame => {
  const result = refs.get(frame.slot)
  if (!map || owner?.value.kind !== "var" || owner.metadata.kind !== "var" || result?.metadata.kind !== "var" || !sameView(result.shape, owner.shape)) return frame
  const position = mapSlot(owner.shape, map)
  const args = frame.args.map((name) => refs.get(name)).filter((ref) => ref && sameView(owner.shape, ref.shape))
  const arg = args[0]
  if (!position || args.length !== 1 || arg?.value.kind !== "var" || arg.metadata.kind !== "var") return frame
  return {
    ...frame,
    mapAlias: { field: map, position, owner: owner.value.name, ownerId: owner.metadata.name, input: arg.value.name, inputId: arg.metadata.name, resultId: result.metadata.name },
  }
}

// A loop can havoc both the payload and ID of a reassigned reference.
// Snapshot their actual agreement on entry. Prove that agreement survives
// every back edge, with no alias premise on independently supplied values.
export const loopMapAliases = (
  owner: Snapshot | undefined,
  map: string | undefined,
  refs: Iterable<Snapshot>,
  written: (e: IrExpr) => boolean,
  fresh: () => string,
  before: IrStmt[],
  checks: IrExpr[]
) => {
  if (!map || !owner) return
  const position = mapSlot(owner.shape, map)
  if (!position) return
  for (const ref of refs) {
    if (ref === owner || ref.ready || ref.shape.option || !sameView(owner.shape, ref.shape) || !(written(ref.value) || written(ref.metadata))) continue
    const alias = binary("==", slotOf(owner.shape, owner.metadata, position), slotOf(ref.shape, ref.metadata, position))
    const payload: IrExpr = { kind: "binop", op: "==", snapshotEquality: true, left: field(owner.value, map), right: field(ref.value, map) }
    const agreement = binary("&&", alias, payload)
    const prior = fresh()
    before.push({ kind: "ghost", declare: true, name: prior, expr: agreement })
    checks.push(binary("==>", variable(prior), agreement))
  }
}

// Allocation IDs are scoped to the method that created them. The callee can
// transfer equality with its own post-state, never a raw ID for a fresh object.
// All other caller-side IDs remain arbitrary, including a possibly new Map.
export const returnedMapMetadata = (call: Extract<IrStmt, { kind: "varDecl" }>, shape: ReferenceShape, receiver: Snapshot | undefined, arbitrary: IrExpr): IrExpr | undefined => {
  const transfer = call.mapResult
  const result = call.effects?.[0]
  if (!transfer || !result || !receiver || !sameView(shape, receiver.shape)) return undefined
  const slot = mapSlot(shape, transfer.field)
  if (!slot) return undefined
  const shared = binary("==", slotOf(shape, variable(result.name), slot), slotOf(shape, variable(transfer.postMetadata), slot))
  const children = shape.slots.map((_, i) => slotOf(shape, arbitrary, i + 1))
  children[slot - 1] = choose(shared, slotOf(shape, receiver.metadata, slot), children[slot - 1]!)
  return metadataOf(shape, tagOf(shape, arbitrary), children)
}

// Request an additional *proof* of sharing when no other Map is constructed.
// This selection only adds obligations. A missing or false equality can never
// certify a caller.
const mayAllocateMap = (fn: IrFunction): boolean => {
  let fresh = false
  for (const e of functionExpressions(fn))
    visitDistinctExpressions(e, (part) => {
      if (part.kind === "map" || (part.kind === "call" && (part.name === "MapCopy" || part.name === "SpFromEntries"))) fresh = true
    })
  return fresh
}

export const checkedMapEffects = async (
  fn: IrFunction,
  outputs: readonly IrParam[],
  ctx: ExprLowerCtx,
  fresh: Fresh,
  shape: ReferenceShape | undefined,
  identity: string
): Promise<readonly IrExpr[]> => {
  if (!fn.recursiveMap || !ctx.typeEnv) return []
  const { owner, map } = fn.recursiveMap
  const position = outputs.findIndex((p) => p.sourceParameter === owner)
  const after = outputs[position]!
  const slot = field(variable(after.name), map)
  const frame: IrExpr = {
    kind: "binop",
    op: "==",
    left: variable(after.name),
    snapshotEquality: true,
    right: { kind: "recordUpdate", base: variable(owner), updates: [{ name: map, value: slot }] },
  }
  const facts: IrExpr[] = [frame]
  const index = shape && mapSlot(shape, map)
  if (index && !mayAllocateMap(fn)) {
    const shadow = variable(outputs[position + 1]!.name)
    facts.push(binary("==", slotOf(shape, variable(identity), index), slotOf(shape, shadow, index)))
    facts.push({ kind: "binop", op: "==", snapshotEquality: true, left: field({ kind: "result" }, map), right: slot })
  }
  return [...facts, ...(await modelTypeRefinements(variable(after.name), after.type, ctx.typeEnv, fresh))]
}
