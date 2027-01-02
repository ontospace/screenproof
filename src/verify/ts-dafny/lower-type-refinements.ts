import { flatMapAsync } from "../../lang/ts/async"
import { instDecl } from "./lower-type-shapes"
import { finiteTypeValues, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { readOwnFlag } from "./record-own-properties"
import type { IrBinOp, IrExpr, IrField, IrType } from "./types"

const literal = (value: string | number | boolean): IrExpr => {
  if (typeof value === "string") return { kind: "string", value }
  if (typeof value === "boolean") return { kind: "bool", value }
  return Number.isSafeInteger(value) ? { kind: "int", value } : { kind: "real", value }
}

const domainPredicate = (target: IrExpr, values: readonly (string | number | boolean)[]): IrExpr | undefined => {
  const unique = [...new Set(values)]
  if (unique.length === 0 || (unique.length === 2 && unique.includes(true) && unique.includes(false))) return undefined
  const matches = unique.map((value): IrExpr => ({ kind: "binop", op: "==", left: target, right: literal(value) }))
  return matches.reduce((left, right) => ({ kind: "binop", op: "||", left, right }))
}

const bin = (op: IrBinOp, left: IrExpr, right: IrExpr): IrExpr => ({ kind: "binop", op, left, right })
const select = (target: IrExpr, field: string): IrExpr => ({ kind: "field", target, field })
const variant = (target: IrExpr, ctorName: string): IrExpr => ({ kind: "isVariant", target, ctorName })

type Fresh = (prefix: string) => string

/** Keep restricted literals and absence cases as proof obligations on the
 * erased Dafny carrier types, including values behind record selectors. */
export const modelTypeRefinements = async (
  target: IrExpr,
  type: IrType,
  env: TypeEnv,
  fresh?: Fresh,
  seen: ReadonlySet<string> = new Set(),
  input = false
): Promise<readonly IrExpr[]> => {
  const finite = await finiteTypeValues(type, env)
  if (finite !== undefined) {
    const predicate = domainPredicate(target, finite)
    return predicate === undefined ? [] : [predicate]
  }
  const resolved = resolveTypeAlias(type, env.decls)
  const sub = async (value: IrExpr, child: IrType): Promise<readonly IrExpr[]> => await modelTypeRefinements(value, child, env, fresh, seen, input)
  if (resolved.kind === "option") {
    const payload: IrExpr = { kind: "field", target, field: "value", unwrapOption: true }
    const present = variant(target, "Some")
    const refinements: IrExpr[] = resolved.absentOnly ? [{ kind: "unop", op: "!", expr: present }] : (await sub(payload, resolved.inner)).map((p) => bin("==>", present, p))
    // An own property must respect the declared input type. A later
    // spread may create an own undefined even in a nominal T[].
    if (input && resolved.inputDefined) refinements.push(bin("==>", present, { kind: "unop", op: "!", expr: variant(payload, "None") }))
    if (resolved.absence !== "both") {
      refinements.push({ kind: "unop", op: "!", expr: variant(target, resolved.absence === "null" ? "None" : "Null") })
    }
    return refinements
  }
  if (resolved.kind === "result") {
    return [
      ...(await sub(select(target, "value"), resolved.ok)).map((p) => bin("==>", variant(target, "Ok"), p)),
      ...(await sub(select(target, "error"), resolved.err)).map((p) => bin("==>", variant(target, "Err"), p)),
    ]
  }
  if (resolved.kind === "tuple") return await flatMapAsync(resolved.elems, async (type, position) => await sub({ kind: "tupleItem", target, position, type }, type))
  if (resolved.kind === "seq" || resolved.kind === "map" || resolved.kind === "set") {
    if (fresh === undefined) return []
    const name = fresh("spTypeItem")
    const item: IrExpr = { kind: "var", name }
    const binder: IrType = resolved.kind === "seq" ? { kind: "prim", name: "int", mathematical: true } : resolved.kind === "set" ? resolved.elem : resolved.key
    const guard = resolved.kind === "seq" ? bin("&&", bin("<=", { kind: "int", value: 0 }, item), bin("<", item, { kind: "len", target })) : bin("in", item, target)
    const value: IrExpr = resolved.kind === "set" ? item : { kind: "index", target, index: item }
    const valueType = resolved.kind === "map" ? resolved.value : resolved.elem
    const checks = [...(await sub(value, valueType)), ...(resolved.kind === "map" ? await sub(item, binder) : [])]
    // A TypeScript element type constrains own values, not missing properties.
    // Keep the numeric range in the guard for exact bounded replay.
    const range = resolved.kind === "seq" ? bin("&&", guard, { kind: "call", name: "SpOwnSlot", ownSlotTest: true, args: [target, item] }) : guard
    // Quantifying the same key once avoids duplicating each enclosing
    // dictionary domain for every leaf in a nested record type.
    const properties = resolved.kind === "map" && checks.length ? [checks.reduce((a, b) => bin("&&", a, b))] : checks
    return properties.map((check): IrExpr => ({ kind: "quant", elementRefinement: true, quantifier: "forall", vars: [{ name, type: binder }], body: bin("==>", range, check) }))
  }
  if (resolved.kind !== "named" || seen.has(resolved.name)) return []
  const decl = instDecl(resolved, env.decls)
  const enclosing = new Set([...seen, resolved.name])
  const fields = async (list: readonly IrField[]): Promise<readonly IrExpr[]> =>
    await flatMapAsync(list, async (f) =>
      f.ownKey === undefined
        ? await modelTypeRefinements(select(target, f.name), f.type, env, fresh, enclosing, input)
        : [bin("==>", { kind: "unop", op: "!", expr: readOwnFlag(target, f) }, variant(select(target, f.ownKey), "None"))]
    )
  if (decl?.kind === "record") return await fields(decl.fields)
  if (decl?.kind === "datatype") return await flatMapAsync(decl.variants, async (v) => (await fields(v.fields)).map((p) => bin("==>", variant(target, v.name), p)))
  return []
}
