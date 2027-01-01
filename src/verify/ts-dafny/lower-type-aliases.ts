import type { IrType, IrTypeDecl } from "./types"

export const substituteType = (type: IrType, bindings: ReadonlyMap<string, IrType>): IrType => {
  if (!bindings.size) return type
  const apply = (value: IrType): IrType => substituteType(value, bindings)
  switch (type.kind) {
    case "named":
      return type.typeArgs === undefined ? (bindings.get(type.name) ?? type) : { ...type, typeArgs: type.typeArgs.map(apply) }
    case "option":
      return { ...type, inner: apply(type.inner) }
    case "result":
      return { ...type, ok: apply(type.ok), err: apply(type.err) }
    case "seq":
    case "set":
      return { ...type, elem: apply(type.elem) }
    case "map":
      return { ...type, key: apply(type.key), value: apply(type.value) }
    case "tuple":
      return { ...type, elems: type.elems.map(apply) }
    default:
      return type
  }
}

const emptyBindings: ReadonlyMap<string, IrType> = new Map()
export const typeBindings = (params: readonly string[], args: readonly IrType[] = []): ReadonlyMap<string, IrType> | undefined =>
  params.length === args.length ? (params.length === 0 ? emptyBindings : new Map(params.map((param, i) => [param, args[i]!]))) : undefined

export const resolveTypeAlias = (type: IrType, decls: ReadonlyMap<string, IrTypeDecl> | undefined, optionsOnly = false): IrType => {
  if (type.kind !== "named" || decls?.get(type.name)?.kind !== "alias") return type
  let current: IrType = type
  const visited = new Set<string>()
  while (current.kind === "named" && !visited.has(current.name)) {
    visited.add(current.name)
    const decl = decls?.get(current.name)
    if (decl?.kind !== "alias") break
    const bindings = typeBindings(decl.typeParams, current.typeArgs)
    if (bindings === undefined) break
    current = substituteType(decl.target, bindings)
  }
  return optionsOnly && current.kind !== "option" ? type : current
}

export const allowUndefined = (type: IrType, decls?: ReadonlyMap<string, IrTypeDecl>): IrType => {
  const option = resolveTypeAlias(type, decls, true)
  if (option.kind !== "option") return { kind: "option", inner: type }
  return option.absence === "null" ? { ...option, absence: "both" } : option
}
