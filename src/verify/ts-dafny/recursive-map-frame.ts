import type { ExprLowerCtx } from "./lower-expr"
import { resolveTypeAlias } from "./lower-type-aliases"
import { modelTypeRefinements } from "./lower-type-refinements"
import { field, variable, type ReferenceShape } from "./reference-shapes"
import type { IrExpr, IrFunction, IrParam, IrStmt, IrType } from "./types"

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
  const effects: IrParam[] = []
  let post: string | undefined
  for (const param of fn.params) {
    const shape = shapeOf(param.type)
    if (!shape) continue
    const data = fresh("spAfter")
    if (param.name === owner) post = data
    effects.push({ name: data, type: param.type }, { name: fresh("spShadow"), type: shape.metadata })
  }
  if (!post) return undefined
  // A fractional cursor may take a non-recursive path. On every recursive
  // edge prove that both source measures use exact integer arithmetic.
  if (recursive) for (const id of [owner, argument]) supplied.push({ kind: "assert", expr: { kind: "call", name: "IsSafeInt", args: [field(variable(id), cursor)] } })
  const init: IrExpr = { kind: "call", name: fn.dafnyName, args: fn.params.map((p) => variable(names.get(p.name)!)) }
  supplied.push(
    { kind: "varDecl", name, type: fn.returnType, mutable: true, init, effects },
    { kind: "assign", target: argument, referenceTarget: field(variable(argument), map), mutatesReference: "map-effect", value: field(variable(post), map) }
  )
  return { steps: supplied, value: variable(name) }
}

export const checkedMapEffects = async (fn: IrFunction, outputs: readonly IrParam[], ctx: ExprLowerCtx, fresh: Fresh): Promise<readonly IrExpr[]> => {
  if (!fn.recursiveMap || !ctx.typeEnv) return []
  const { owner, map } = fn.recursiveMap
  const after = outputs.find((p) => p.sourceParameter === owner)!
  const slot = field(variable(after.name), map)
  const frame: IrExpr = {
    kind: "binop",
    op: "==",
    left: variable(after.name),
    snapshotEquality: true,
    right: { kind: "recordUpdate", base: variable(owner), updates: [{ name: map, value: slot }] },
  }
  return [frame, ...(await modelTypeRefinements(variable(after.name), after.type, ctx.typeEnv, fresh))]
}
