import { heritageExpression } from "../../lang/ts"
import { questionTokenOf } from "../../lang/ts/compat"
import type { TsModule } from "../ast-utils"
import type { Discriminant } from "./lower-discriminant"
import { dafnySafeName } from "./lower-stmt-helpers"
import { allowUndefined, checkTypeRef, finiteTypeValues, lowerTypeNode, resolveTypeAlias, lookupTypeDecl, typeReferenceScope, type TypeEnv } from "./lower-types"
import { carrierKey, fieldsKey, freshTypeName, instDecl, toDafnyIdent, typeKey, typeParamNames } from "./lower-type-shapes"
import { fieldLayouts, logicalFields } from "./record-own-properties"
import type { IrField, IrType, IrTypeDecl } from "./types"

export type RecordDecl = Extract<IrTypeDecl, { kind: "record" }>
export type VariantDecl = Extract<IrTypeDecl, { kind: "datatype" }>

export const propertyName = (ts: TsModule, name: import("../../lang/ts").PropertyName): string | undefined =>
  ts.isIdentifier(name) || ts.isStringLiteral(name) ? name.text : undefined

export const supportedFieldName = (name: string): boolean => name !== "__proto__" && /^[a-zA-Z_][a-zA-Z_0-9]*$/.test(dafnySafeName(name))

export const lowerMembers = async (
  ts: TsModule,
  members: readonly import("../../lang/ts").TypeElement[],
  env: TypeEnv,
  preferReal: boolean
): Promise<readonly IrField[] | undefined> => {
  const fields: IrField[] = []
  const seen = new Set<string>()
  for (const member of members) {
    if (!ts.isPropertySignature(member) || member.type === undefined) return undefined
    const name = propertyName(ts, member.name)
    if (name === undefined || !supportedFieldName(name) || seen.has(dafnySafeName(name))) return undefined
    seen.add(dafnySafeName(name))
    const declared = await lowerTypeNode(ts, member.type, env, preferReal)
    const type = (await env.annotateFieldType?.(member, declared)) ?? declared
    const optional = questionTokenOf(member) !== undefined
    fields.push({ name, type: optional ? allowUndefined(type, env.decls) : type, ...(optional ? { optional: true, requiredType: type } : {}) })
  }
  return fields
}

export const recordDecl = async (type: IrType, env: TypeEnv): Promise<RecordDecl | undefined> => {
  if (type.kind === "named") await lookupTypeDecl(env, type.name)
  const d = instDecl(type, env.decls)
  return d?.kind === "record" ? { ...d, fields: logicalFields(d.fields) } : undefined
}

export const intersectFields = (groups: readonly (readonly IrField[])[]): readonly IrField[] | undefined => {
  const fields = new Map<string, IrField>()
  for (const group of groups) {
    for (const field of group) {
      const existing = fields.get(dafnySafeName(field.name))
      if (
        existing !== undefined &&
        (existing.name !== field.name ||
          typeKey(existing.type) !== typeKey(field.type) ||
          existing.optional !== field.optional ||
          typeKey(existing.requiredType ?? existing.type) !== typeKey(field.requiredType ?? field.type))
      )
        return undefined
      fields.set(dafnySafeName(field.name), field)
    }
  }
  return [...fields.values()]
}

export const lowerInterfaceMembers = async (ts: TsModule, stmt: import("../../lang/ts").InterfaceDeclaration, env: TypeEnv): Promise<readonly IrField[] | undefined> => {
  const own = await lowerMembers(ts, stmt.members, env, false)
  if (own === undefined) return undefined
  const inherited: (readonly IrField[])[] = []
  for (const clause of stmt.heritageClauses ?? []) {
    for (const base of clause.types) {
      const type = await checkTypeRef(ts, base, heritageExpression(base), base.typeArguments ?? [], env, false)
      const d = await recordDecl(type, env)
      if (d === undefined) return undefined
      inherited.push(d.fields)
    }
  }
  return intersectFields([...inherited, own])
}

interface TaggedFields {
  readonly tag: Discriminant
  readonly fields: readonly IrField[]
}

const singleTag = async (field: IrField | undefined, env: TypeEnv): Promise<Discriminant | undefined> => {
  if (field === undefined || field.optional) return undefined
  const choices = await finiteTypeValues(field.type, env)
  return choices?.length === 1 ? choices[0] : undefined
}

const discriminant = async (groups: readonly (readonly IrField[])[], env: TypeEnv): Promise<{ readonly key: string; readonly variants: readonly TaggedFields[] } | undefined> => {
  for (const first of groups[0] ?? []) {
    const firstTag = await singleTag(first, env)
    if (firstTag === undefined) continue
    const names = new Set<Discriminant>()
    const variants: TaggedFields[] = []
    for (const fields of groups) {
      const tag = await singleTag(
        fields.find((f) => f.name === first.name),
        env
      )
      if (tag === undefined || typeof tag !== typeof firstTag || names.has(tag)) break
      names.add(tag)
      variants.push({ tag, fields: fields.filter((f) => f.name !== first.name) })
    }
    if (variants.length === groups.length) return { key: first.name, variants }
  }
  return undefined
}

const consistentSelectors = (variants: readonly TaggedFields[], env: TypeEnv): boolean => {
  const selectors = new Map<string, { readonly name: string; readonly carrier: string }>()
  for (const { fields } of variants) {
    for (const field of fields) {
      const name = dafnySafeName(field.name)
      const carrier = carrierKey(field.type, env.decls)
      const prior = selectors.get(name)
      if (prior !== undefined && (prior.name !== field.name || prior.carrier !== carrier)) return false
      selectors.set(name, { name: field.name, carrier })
    }
  }
  return true
}

export const lowerDiscriminated = async (
  ts: TsModule,
  site: import("../../lang/ts").TypeNode,
  members: readonly IrType[],
  env: TypeEnv,
  declared?: { readonly name: string; readonly typeParams: readonly string[] }
): Promise<VariantDecl | undefined> => {
  if (members.length < 2) return undefined
  const groups: (readonly IrField[])[] = []
  for (const member of members) {
    const d = instDecl(member, env.decls)
    if (d?.kind === "record") groups.push(logicalFields(d.fields))
    else if (d?.kind === "datatype" && d.tagField !== undefined && d.variants.every((v) => v.tag !== undefined)) {
      groups.push(...d.variants.map((v) => [{ name: d.tagField!, type: { kind: "literal", value: v.tag! } } as const, ...logicalFields(v.fields)]))
    } else return undefined
  }
  const tagged = await discriminant(groups, env)
  if (tagged === undefined || !consistentSelectors(tagged.variants, env)) return undefined
  const typeParams = declared?.typeParams ?? typeParamNames(ts, typeReferenceScope(site, env))
  const key = JSON.stringify([tagged.key, tagged.variants.map((v) => JSON.stringify([v.tag, fieldsKey(v.fields)])).sort(), typeParams])
  const prior = declared === undefined ? env.unionShapes?.get(key) : undefined
  const priorDecl = prior === undefined ? undefined : env.decls.get(prior)
  if (priorDecl?.kind === "datatype") return priorDecl
  const name = declared?.name ?? freshTypeName("spUnion", env)
  const used = new Set<string>()
  const layouts = fieldLayouts(
    tagged.variants.map(({ fields }) => fields),
    tagged.key
  )
  const variants = tagged.variants.map(({ tag }, i) => {
    const spelling = toDafnyIdent(String(tag))
    let ctor = `${name}_${spelling[0]!.toUpperCase()}${spelling.slice(1)}`
    while (used.has(ctor)) ctor = `${ctor}_`
    used.add(ctor)
    return { name: ctor, tag, fields: layouts[i]! }
  })
  const d: VariantDecl = { kind: "datatype", name, typeParams, variants, tagField: tagged.key }
  if (declared === undefined) {
    env.decls.set(name, d)
    env.unionShapes?.set(key, name)
  }
  return d
}

// Keep function values unlowered. The marker records just the signature
// eligible for the separately checked single-observation transformation.
export const predicateType = async (ts: TsModule, node: import("../../lang/ts").FunctionTypeNode, env: TypeEnv): Promise<IrType> => {
  if (node.type.kind === ts.SyntaxKind.BooleanKeyword && node.parameters.length === 1 && !node.typeParameters) {
    const arg = node.parameters[0]!
    const input = resolveTypeAlias(await lowerTypeNode(ts, arg.type, env), env.decls)
    if (!arg.questionToken && !arg.dotDotDotToken && input.kind === "prim" && input.name === "string") return { kind: "unknown", observation: "text-boolean" }
  }
  return { kind: "unknown" }
}
