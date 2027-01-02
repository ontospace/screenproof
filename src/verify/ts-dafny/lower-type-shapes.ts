import type { TsModule, TsNode } from "../ast-utils"
import { escapeDafnyDollar } from "./lower-stmt-helpers"
import { resolveTypeAlias, substituteType, typeBindings } from "./lower-type-aliases"
import type { TypeEnv } from "./lower-types"
import { fieldLayouts } from "./record-own-properties"
import type { IrField, IrType, IrTypeDecl } from "./types"

export const toDafnyIdent = (name: string): string => {
  const cleaned = escapeDafnyDollar(name).replace(/[^A-Za-z0-9_]/g, "_")
  return cleaned.length === 0 ? "T" : /^[0-9]/.test(cleaned) ? `T_${cleaned}` : cleaned
}

export const typeKey = (type: IrType): string => {
  switch (type.kind) {
    case "prim":
      return type.runtime ?? type.name
    case "named":
      return JSON.stringify([type.name, type.typeArgs?.map(typeKey) ?? []])
    case "option":
      return JSON.stringify(["option", type.absence ?? "undefined", type.absentOnly ?? false, typeKey(type.inner)])
    case "seq":
    case "set":
      return JSON.stringify([type.kind, typeKey(type.elem)])
    case "map":
      return JSON.stringify([type.kind, type.objectProperties ?? false, typeKey(type.key), typeKey(type.value)])
    case "result":
      return JSON.stringify([type.kind, typeKey(type.ok), typeKey(type.err)])
    case "tuple":
      return JSON.stringify([type.kind, type.elems.map(typeKey)])
    case "literal":
      return JSON.stringify([type.kind, type.value])
    case "unknown":
      return type.observation ?? "unknown"
  }
}

export const fieldsKey = (fields: readonly IrField[]): string =>
  JSON.stringify(
    [...fields]
      .sort((a, b) => a.name.localeCompare(b.name))
      .map(({ name, type, optional, requiredType }) => [name, typeKey(type), optional ?? false, requiredType && typeKey(requiredType)])
  )

/** The representation used by a shared datatype selector. Literal and
 * absence domains are separate obligations, but numeric runtime families
 * must stay distinct even when both naïvely emit as Dafny int. */
export const carrierKey = (type: IrType, decls: ReadonlyMap<string, IrTypeDecl>, seen: ReadonlySet<string> = new Set()): string => {
  if (type.kind === "named" && seen.has(type.name)) return typeKey(type)
  const resolved = resolveTypeAlias(type, decls)
  const next = type.kind === "named" ? new Set([...seen, type.name]) : seen
  const key = (t: IrType): string => carrierKey(t, decls, next)
  switch (resolved.kind) {
    case "option":
      return JSON.stringify([resolved.kind, key(resolved.inner)])
    case "seq":
    case "set":
      return JSON.stringify([resolved.kind, key(resolved.elem)])
    case "map":
      return JSON.stringify([resolved.kind, resolved.objectProperties ?? false, key(resolved.key), key(resolved.value)])
    case "tuple":
      return JSON.stringify([resolved.kind, resolved.elems.map(key)])
    case "result":
      return JSON.stringify([resolved.kind, key(resolved.ok), key(resolved.err)])
    default:
      return typeKey(resolved)
  }
}

export const typeParamNames = (ts: TsModule, node: TsNode): readonly string[] => {
  const names = new Set<string>()
  for (let current: TsNode | undefined = node; current !== undefined; current = current.parent) {
    if (!ts.isSourceFile(current) && "typeParameters" in current) {
      const params = current.typeParameters as readonly import("../../lang/ts").TypeParameterDeclaration[] | undefined
      for (const param of params ?? []) names.add(param.name.text)
    }
  }
  return [...names]
}

const usedParams = (candidates: readonly string[], roots: readonly IrType[]): readonly string[] => {
  const used = new Set<string>()
  const visit = (type: IrType): void => {
    switch (type.kind) {
      case "named":
        used.add(type.name)
        type.typeArgs?.forEach(visit)
        break
      case "option":
        visit(type.inner)
        break
      case "seq":
      case "set":
        visit(type.elem)
        break
      case "map":
        visit(type.key)
        visit(type.value)
        break
      case "result":
        visit(type.ok)
        visit(type.err)
        break
      case "tuple":
        type.elems.forEach(visit)
        break
    }
  }
  roots.forEach(visit)
  return candidates.filter((param) => used.has(param))
}

const ref = (name: string, params: readonly string[]): IrType => ({
  kind: "named",
  name,
  ...(params.length > 0 ? { typeArgs: params.map((p): IrType => ({ kind: "named", name: p })) } : {}),
})

export const freshTypeName = (prefix: string, env: TypeEnv): string => {
  let i = 1
  while (env.decls.has(`${prefix}_${i}`) || env.declLoaders?.has(`${prefix}_${i}`)) i += 1
  return `${prefix}_${i}`
}

export const internRecord = (fields: readonly IrField[], env: TypeEnv, candidates: readonly string[] = []): IrType => {
  const params = usedParams(
    candidates,
    fields.map((field) => field.type)
  )
  const key = JSON.stringify([fieldsKey(fields), params])
  const prior = env.recordShapes?.get(key)
  if (prior !== undefined) return ref(prior, params)
  const name = freshTypeName("spRecord", env)
  env.decls.set(name, { kind: "record", name, typeParams: params, fields: fieldLayouts([fields])[0]! })
  env.recordShapes?.set(key, name)
  return ref(name, params)
}

export const internLiterals = (values: readonly (string | number | boolean)[], primitive: IrType, env: TypeEnv): IrType => {
  const key = JSON.stringify([typeKey(primitive), [...new Set(values)].sort()])
  const prior = env.literalShapes?.get(key)
  if (prior !== undefined) return ref(prior, [])
  const name = freshTypeName("spLiterals", env)
  env.decls.set(name, { kind: "alias", name, typeParams: [], target: primitive, literalValues: values })
  if (primitive.kind === "prim" && primitive.name === "string") env.stringLiteralUnions.add(name)
  env.literalShapes?.set(key, name)
  return ref(name, [])
}

export const instDecl = (type: IrType, decls: ReadonlyMap<string, IrTypeDecl> | undefined): IrTypeDecl | undefined => {
  const target = resolveTypeAlias(type, decls)
  if (target.kind !== "named") return undefined
  const d = decls?.get(target.name)
  if (d === undefined || d.kind === "opaque") return d
  const bindings = typeBindings(d.typeParams, target.typeArgs)
  if (bindings === undefined) return undefined
  if (bindings.size === 0) return d
  const fields = (items: readonly IrField[]): readonly IrField[] =>
    items.map((f) => ({ ...f, type: substituteType(f.type, bindings), ...(f.requiredType ? { requiredType: substituteType(f.requiredType, bindings) } : {}) }))
  if (d.kind === "record") return { ...d, fields: fields(d.fields) }
  if (d.kind === "datatype") return { ...d, variants: d.variants.map((v) => ({ ...v, fields: fields(v.fields) })) }
  return { ...d, target: substituteType(d.target, bindings) }
}

export const formatIrType = (t: IrType): string => {
  switch (t.kind) {
    case "prim":
      return t.name === "unit" ? "()" : t.name
    case "option":
      return `Option<${formatIrType(t.inner)}>`
    case "result":
      return `Result<${formatIrType(t.ok)}, ${formatIrType(t.err)}>`
    case "seq":
      return `seq<${formatIrType(t.elem)}>`
    case "set":
      return `set<${formatIrType(t.elem)}>`
    case "map":
      return `map<${formatIrType(t.key)}, ${formatIrType(t.value)}>`
    case "tuple":
      return `(${t.elems.map(formatIrType).join(", ")})`
    case "named":
      return t.typeArgs && t.typeArgs.length > 0 ? `${t.name}<${t.typeArgs.map(formatIrType).join(", ")}>` : t.name
    case "literal":
      return typeof t.value === "string" ? "string" : typeof t.value === "boolean" ? "bool" : Number.isInteger(t.value) ? "int" : "real"
    case "unknown":
      return "__UnresolvedType__"
  }
}
