import { resolveTypeAlias } from "./lower-type-aliases"
import { typeKey } from "./lower-type-shapes"
import type { IrExpr, IrType, IrTypeDecl } from "./types"

/** An empty array literal has no elements with which to infer a type.
 * Preserve the other branch's slot layout through a local binding. */
export const conditionalType = (e: Extract<IrExpr, { kind: "ternary" }>, left: IrType, right: IrType, decls?: ReadonlyMap<string, IrTypeDecl>): IrType => {
  if (e.thenExpr.kind === "seq" && !e.thenExpr.elems.length && resolveTypeAlias(right, decls).kind === "seq") return right
  if (e.elseExpr.kind === "seq" && !e.elseExpr.elems.length && resolveTypeAlias(left, decls).kind === "seq") return left
  return joinValueTypes(left, right, decls)
}

/** Join the types of actual runtime alternatives before emitting a branch. */
export const joinValueTypes = (left: IrType, right: IrType, decls: ReadonlyMap<string, IrTypeDecl> | undefined, seen: ReadonlySet<string> = new Set()): IrType => {
  if (typeKey(left) === typeKey(right)) return left
  const pair = JSON.stringify([typeKey(left), typeKey(right)])
  if (seen.has(pair)) return { kind: "unknown" }
  const a = resolveTypeAlias(left, decls)
  const b = resolveTypeAlias(right, decls)
  if (typeKey(a) === typeKey(b)) return a
  if (a.kind === "option" || b.kind === "option") {
    const absenceOf = (type: IrType): "null" | "undefined" | "both" | undefined => (type.kind === "option" ? (type.absence ?? "undefined") : undefined)
    const innerOf = (type: IrType): IrType | undefined => (type.kind === "option" ? (type.absentOnly ? undefined : type.inner) : type)
    const absA = absenceOf(a)
    const absB = absenceOf(b)
    const absence = absA === absB ? absA! : absA === undefined ? absB! : absB === undefined ? absA : "both"
    const innerA = innerOf(a)
    const innerB = innerOf(b)
    if (innerA === undefined && innerB === undefined) return { kind: "option", absence, absentOnly: true, inner: { kind: "prim", name: "bool" } }
    const inner = innerA === undefined ? innerB! : innerB === undefined ? innerA : joinValueTypes(innerA, innerB, decls, new Set([...seen, pair]))
    return { kind: "option", absence, inner }
  }
  const number = (type: IrType): boolean => type.kind === "prim" && type.runtime !== "bigint" && (type.name === "int" || type.name === "real" || type.name === "nat")
  if (number(a) && number(b) && a.kind === "prim" && b.kind === "prim") return { kind: "prim", name: a.name === "real" || b.name === "real" ? "real" : "int" }
  return { kind: "unknown" }
}
