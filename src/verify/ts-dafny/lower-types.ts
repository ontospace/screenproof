import { forEachChildAsync, mapAsync } from "../../lang/ts/async"
import { payloadType, textObjectUnion } from "./js-value-model"
// Lowers TypeScript types, interfaces, unions, tuples, and collections to Dafny IR types.
import type { TsModule, TsNode, TsSourceFile } from "../ast-utils"
import { lowerEnum, type EnumMemberInfo } from "./lower-enums"
import { primitiveBrandCarrier } from "./lower-primitive-brand"
import { arraySlotType } from "./slot-layout"
import { allowUndefined, resolveTypeAlias, substituteType, typeBindings } from "./lower-type-aliases"
import { intersectFields, lowerDiscriminated, lowerInterfaceMembers, lowerMembers, predicateType, propertyName, recordDecl, supportedFieldName } from "./lower-type-members"
import { constArrayLiterals, queriedConst } from "./lower-type-query"
import { internLiterals, internRecord, toDafnyIdent, typeKey, typeParamNames } from "./lower-type-shapes"
import { fieldLayouts } from "./record-own-properties"
import type { IrField, IrType, IrTypeDecl } from "./types"

export type { EnumMemberInfo } from "./lower-enums"
export { allowUndefined, resolveTypeAlias } from "./lower-type-aliases"
export { formatIrType } from "./lower-type-shapes"

type TypeNode = import("../../lang/ts").TypeNode
type TypeDeclaration = import("../../lang/ts").TypeAliasDeclaration | import("../../lang/ts").InterfaceDeclaration | import("../../lang/ts").EnumDeclaration
type TypeReference = import("../../lang/ts").TypeReferenceNode | import("../../lang/ts").ExpressionWithTypeArguments

export interface TypeEnv {
  slotValues?: boolean
  materializeSlots?: boolean
  readonly decls: Map<string, IrTypeDecl>
  readonly opaqueTypes: Set<string>
  readonly typeHints: Map<string, "nat" | "int" | "real">
  readonly realVars: Set<string>
  readonly stringLiteralUnions: Set<string>
  readonly enums: Map<string, Map<string, EnumMemberInfo>>
  readonly declLoaders?: Map<string, () => Promise<IrTypeDecl>>
  readonly loadingDecls?: Set<string>
  readonly recordShapes?: Map<string, string>
  readonly unionShapes?: Map<string, string>
  readonly literalShapes?: Map<string, string>
  readonly annotationSources?: WeakMap<TsSourceFile, TsSourceFile>
  readonly annotationScopes?: WeakMap<TsSourceFile, TsNode>
  readonly annotationNames?: WeakMap<TsSourceFile, ReadonlyMap<string, string>>
  readonly annotationTypeNames?: Set<string>
  readonly localTypeNames?: Set<string>
  resolveName?: (node: TypeReference, rawName: string) => Promise<string | undefined>
  resolveExternalType?: (source: TsSourceFile, rawName: string, scope: TsNode) => Promise<string | undefined>
  resolveConstInit?: (sf: TsSourceFile, name: string) => { readonly sf: TsSourceFile; readonly expr: import("../../lang/ts").Expression } | undefined
  opaqueBigInt?: (node: import("../../lang/ts").TypeAliasDeclaration) => Promise<boolean>
  readonly opaqueBigInts?: Set<string>
  resolveBrand?: (node: TsNode) => Promise<string | undefined>
  declarationName?: (node: TypeDeclaration, rawName: string) => string
  annotateFieldType?: (field: import("../../lang/ts").PropertySignature, declared: IrType) => Promise<IrType>
}

export const createTypeEnv = (): TypeEnv => ({
  decls: new Map(),
  opaqueTypes: new Set(),
  opaqueBigInts: new Set(),
  typeHints: new Map(),
  realVars: new Set(),
  stringLiteralUnions: new Set(),
  enums: new Map(),
  declLoaders: new Map(),
  loadingDecls: new Set(),
  recordShapes: new Map(),
  unionShapes: new Map(),
  literalShapes: new Map(),
  annotationSources: new WeakMap(),
  annotationScopes: new WeakMap(),
  annotationNames: new WeakMap(),
  annotationTypeNames: new Set(),
  localTypeNames: new Set(),
})

export const typeReferenceSource = (node: TsNode, env: TypeEnv): TsSourceFile => {
  const source = node.getSourceFile()
  return env.annotationSources?.get(source) ?? source
}

export const typeReferenceScope = (node: TsNode, env: TypeEnv): TsNode => env.annotationScopes?.get(node.getSourceFile()) ?? node

export const PRIM_BIGINT: IrType = { kind: "prim", name: "int", runtime: "bigint" }
export const PRIM_INT: IrType = { kind: "prim", name: "int" }
export const PRIM_REAL: IrType = { kind: "prim", name: "real" }
export const PRIM_BOOL: IrType = { kind: "prim", name: "bool" }
export const PRIM_STRING: IrType = { kind: "prim", name: "string" }
const PRIM_UNIT: IrType = { kind: "prim", name: "unit" }
export const UNKNOWN_TYPE: IrType = { kind: "unknown" }

type FiniteLiteral = string | number | boolean

export const lookupTypeDecl = async (env: TypeEnv, name: string): Promise<IrTypeDecl | undefined> => {
  const prior = env.decls.get(name)
  if (prior !== undefined || env.loadingDecls?.has(name)) return prior
  const loader = env.declLoaders?.get(name)
  if (loader === undefined) return undefined
  env.loadingDecls?.add(name)
  try {
    const decl = await loader()
    env.decls.set(name, decl)
    return decl
  } finally {
    env.loadingDecls?.delete(name)
  }
}

export const finiteTypeValues = async (type: IrType, env: TypeEnv): Promise<readonly FiniteLiteral[] | undefined> => {
  let current = type
  const visited = new Set<string>()
  while (current.kind === "named" && !visited.has(current.name)) {
    visited.add(current.name)
    const d = await lookupTypeDecl(env, current.name)
    if (d?.kind !== "alias") return undefined
    const bindings = typeBindings(d.typeParams, current.typeArgs)
    if (bindings === undefined) return undefined
    if (d.literalValues !== undefined) return d.literalValues
    current = substituteType(d.target, bindings)
  }
  return current.kind === "literal" ? [current.value] : undefined
}

const literalValue = (ts: TsModule, node: import("../../lang/ts").LiteralTypeNode): FiniteLiteral | undefined => {
  const lit = node.literal
  if (ts.isStringLiteral(lit)) return lit.text
  if (ts.isNumericLiteral(lit)) return Number(lit.text)
  if (lit.kind === ts.SyntaxKind.TrueKeyword) return true
  if (lit.kind === ts.SyntaxKind.FalseKeyword) return false
  if (ts.isPrefixUnaryExpression(lit) && lit.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(lit.operand)) return -Number(lit.operand.text)
  return undefined
}

const finiteBaseType = (values: readonly FiniteLiteral[], preferReal: boolean): IrType => {
  if (values.length === 0) return UNKNOWN_TYPE
  if (values.every((v) => typeof v === "string")) return PRIM_STRING
  if (values.every((v) => typeof v === "boolean")) return PRIM_BOOL
  if (values.every((v) => typeof v === "number" && Number.isFinite(v))) {
    return !preferReal && values.every((v) => typeof v === "number" && Number.isSafeInteger(v)) ? PRIM_INT : PRIM_REAL
  }
  return UNKNOWN_TYPE
}

const lowerFinite = (values: readonly FiniteLiteral[], env: TypeEnv, preferReal: boolean): IrType => {
  const base = finiteBaseType(values, preferReal)
  return base.kind === "unknown" ? base : internLiterals(values, base, env)
}

const undefinedType: IrType = { kind: "option", inner: PRIM_BOOL, absence: "undefined", absentOnly: true }
const nullType: IrType = { kind: "option", inner: PRIM_BOOL, absence: "null", absentOnly: true }

const unionParts = (types: readonly IrType[], env: TypeEnv): { readonly payloads: readonly IrType[]; readonly absence?: "both" | "null" | "undefined" } => {
  let wantNull = false
  let wantUndefined = false
  const payloads: IrType[] = []
  for (const type of types) {
    const resolved = resolveTypeAlias(type, env.decls, true)
    if (resolved.kind !== "option") payloads.push(type)
    else {
      wantNull ||= resolved.absence === "null" || resolved.absence === "both"
      wantUndefined ||= resolved.absence !== "null"
      if (!resolved.absentOnly) payloads.push(resolved.inner)
    }
  }
  const absence = wantNull ? (wantUndefined ? "both" : "null") : wantUndefined ? "undefined" : undefined
  return { payloads, ...(absence === undefined ? {} : { absence }) }
}

const mergeUnion = async (
  ts: TsModule,
  site: TypeNode,
  types: readonly IrType[],
  env: TypeEnv,
  preferReal: boolean,
  declared?: { readonly name: string; readonly typeParams: readonly string[] }
): Promise<IrType> => {
  const { payloads, absence } = unionParts(types, env)
  const distinct = [...new Map(payloads.map((t) => [typeKey(t), t])).values()]
  if (distinct.length === 0) return absence === undefined ? UNKNOWN_TYPE : { kind: "option", inner: PRIM_BOOL, absence, absentOnly: true }
  const wrap = (inner: IrType): IrType => (absence === undefined || inner.kind === "unknown" ? inner : { kind: "option", inner, absence })
  if (distinct.length === 1) return wrap(distinct[0]!)
  const values = await mapAsync(distinct, async (t) => await finiteTypeValues(t, env))
  if (values.every((v) => v !== undefined)) return wrap(lowerFinite(values.flat(), env, preferReal))
  const primitives = distinct.map((t) => resolveTypeAlias(t, env.decls))
  if (primitives[0]?.kind === "prim" && primitives.every((p) => typeKey(p) === typeKey(primitives[0]!))) return wrap(primitives[0])
  const textObject = textObjectUnion(primitives, env)
  if (textObject) return wrap(textObject)
  const d = await lowerDiscriminated(ts, site, distinct, env, absence === undefined ? declared : undefined)
  if (d === undefined) return UNKNOWN_TYPE
  if (!env.decls.has(d.name)) env.decls.set(d.name, d)
  const args = d.typeParams.map((name): IrType => ({ kind: "named", name }))
  return wrap({ kind: "named", name: d.name, ...(args.length === 0 ? {} : { typeArgs: args }) })
}

const recordUtility = async (ts: TsModule, site: TypeReference, mode: string, args: readonly IrType[], env: TypeEnv): Promise<IrType> => {
  const target = args[0] === undefined ? undefined : await recordDecl(args[0], env)
  if (target === undefined) return UNKNOWN_TYPE
  let fields: readonly IrField[]
  if (mode === "Partial") {
    fields = target.fields.map((f) => ({ ...f, type: allowUndefined(f.type, env.decls), optional: true, requiredType: f.requiredType ?? f.type }))
  } else if (mode === "Required") {
    // Remove only the optional modifier. Keep explicit undefined and null
    // from the declared type, including through Partial and generic aliases.
    fields = target.fields.map(({ name, type, requiredType }) => ({ name, type: requiredType ?? type }))
  } else {
    const keys = args[1] === undefined ? undefined : await finiteTypeValues(args[1], env)
    if (keys === undefined || keys.some((k) => typeof k !== "string")) return UNKNOWN_TYPE
    if (mode === "Pick" && keys.some((k) => !target.fields.some((f) => f.name === k))) return UNKNOWN_TYPE
    fields = target.fields.filter((f) => keys.includes(f.name) === (mode === "Pick"))
  }
  return internRecord(fields, env, typeParamNames(ts, typeReferenceScope(site, env)))
}

export const checkTypeRef = async (ts: TsModule, node: TypeReference, name: TsNode, args: readonly TypeNode[], env: TypeEnv, preferReal: boolean): Promise<IrType> => {
  const rawName = ts.isIdentifier(name) ? name.text : name.getText()
  const typeParam = ts.isIdentifier(name) && typeParamNames(ts, typeReferenceScope(node, env)).includes(rawName)
  if (typeParam) return { kind: "named", name: rawName }
  const lexicalName = await env.resolveName?.(node, rawName)
  const source = typeReferenceSource(node, env)
  const annotatedName = env.annotationNames?.get(source)?.get(rawName)
  const lexicalExists = lexicalName !== undefined && (env.decls.has(lexicalName) || env.declLoaders?.has(lexicalName) === true)
  const canUseAnnotation = !lexicalExists || (source !== node.getSourceFile() && !env.localTypeNames?.has(lexicalName))
  const resolvedName = canUseAnnotation ? (annotatedName ?? (await env.resolveExternalType?.(source, rawName, typeReferenceScope(node, env))) ?? lexicalName) : lexicalName
  const typeName = resolvedName ?? toDafnyIdent(rawName)
  const found = await lookupTypeDecl(env, typeName)
  const lowered = await mapAsync(args, async (a) => await lowerTypeNode(ts, a, env, preferReal))
  const named: IrType = { kind: "named", name: typeName, ...(lowered.length === 0 ? {} : { typeArgs: lowered }) }
  if (found !== undefined || env.loadingDecls?.has(typeName) || resolvedName !== undefined) return named
  if (typeReferenceSource(node, env) !== node.getSourceFile() && lowered.length === 0) {
    if (rawName === "nat") return { kind: "prim", name: "nat" }
    if (rawName === "int") return PRIM_INT
    if (rawName === "real") return PRIM_REAL
  }

  const a = lowered[0] ?? UNKNOWN_TYPE
  const b = lowered[1] ?? UNKNOWN_TYPE
  switch (rawName) {
    case "Date":
      // An unshadowed Date can be carried through a record and tested for
      // absence. The abstract sort provides no methods or assumptions about
      // the timestamp. A user declaration was resolved above.
      if (args.length) return UNKNOWN_TYPE
      env.opaqueTypes.add(typeName)
      env.decls.set(typeName, { kind: "opaque", name: typeName })
      return named
    case "Array":
    case "ReadonlyArray":
      return { kind: "seq", elem: env.slotValues ? arraySlotType(a, env.decls, env.materializeSlots) : a }
    case "Set":
    case "ReadonlySet":
      return { kind: "set", elem: a }
    case "Map":
    case "ReadonlyMap":
      return { kind: "map", key: a, value: b }
    case "Record": {
      const keys = await finiteTypeValues(a, env)
      if (keys !== undefined && keys.every((k): k is string => typeof k === "string" && supportedFieldName(k))) {
        const fields = [...new Set(keys)].map((name) => ({ name, type: b }))
        const safe = intersectFields([fields])
        return safe === undefined ? UNKNOWN_TYPE : internRecord(safe, env, typeParamNames(ts, typeReferenceScope(node, env)))
      }
      return { kind: "map", key: a, value: b, objectProperties: true }
    }
    case "Readonly":
      return a
    case "Promise":
      return UNKNOWN_TYPE
    case "Partial":
    case "Required":
    case "Pick":
    case "Omit":
      return await recordUtility(ts, node, rawName, lowered, env)
    case "NonNullable": {
      const inner = resolveTypeAlias(a, env.decls, true)
      return inner.kind === "option" ? (inner.absentOnly ? UNKNOWN_TYPE : inner.inner) : a
    }
    case "Exclude":
    case "Extract": {
      const values = await finiteTypeValues(a, env)
      const filter = await finiteTypeValues(b, env)
      return values !== undefined && filter !== undefined
        ? lowerFinite(
            values.filter((v) => filter.includes(v) === (rawName === "Extract")),
            env,
            preferReal
          )
        : UNKNOWN_TYPE
    }
    case "Option":
      return source === node.getSourceFile() ? UNKNOWN_TYPE : { kind: "option", inner: a }
    case "Result":
      return source === node.getSourceFile() ? UNKNOWN_TYPE : { kind: "result", ok: a, err: b }
    default:
      return named
  }
}

const indexedType = async (ts: TsModule, node: import("../../lang/ts").IndexedAccessTypeNode, env: TypeEnv, preferReal: boolean): Promise<IrType> => {
  let query = node.objectType
  while (ts.isParenthesizedTypeNode(query)) query = query.type
  if (ts.isTypeQueryNode(query) && node.indexType.kind === ts.SyntaxKind.NumberKeyword) {
    const value = queriedConst(ts, query, env)
    if (value === undefined || !ts.isArrayLiteralExpression(value)) return UNKNOWN_TYPE
    const values = constArrayLiterals(ts, typeReferenceSource(query, env), value, new Set(), env.resolveConstInit)
    return values !== undefined ? lowerFinite(values, env, preferReal) : UNKNOWN_TYPE
  }
  const base = await lowerTypeNode(ts, node.objectType, env, preferReal)
  const obj = resolveTypeAlias(base, env.decls)
  const index = await lowerTypeNode(ts, node.indexType, env, preferReal)
  const finite = await finiteTypeValues(index, env)
  const loweredIndex = resolveTypeAlias(index, env.decls)
  if (obj.kind === "seq" && loweredIndex.kind === "prim" && isIntLikeType(loweredIndex) && loweredIndex.runtime !== "bigint") return obj.elem
  if (obj.kind === "tuple" && finite?.every((i) => typeof i === "number" && Number.isInteger(i) && i >= 0 && i < obj.elems.length)) {
    return await mergeUnion(
      ts,
      node,
      finite.map((i) => obj.elems[Number(i)]!),
      env,
      preferReal
    )
  }
  const d = await recordDecl(base, env)
  if (d === undefined || finite === undefined) return UNKNOWN_TYPE
  const fields = finite.map((k) => d.fields.find((f) => f.name === k)?.type ?? UNKNOWN_TYPE)
  if (fields.some((t) => t.kind === "unknown")) return UNKNOWN_TYPE
  return await mergeUnion(ts, node, fields, env, preferReal)
}

/** Lower a single TypeScript `TypeNode` into an `IrType`. */
export const lowerTypeNode = async (ts: TsModule, node: TypeNode | undefined, env: TypeEnv, preferReal = false): Promise<IrType> => {
  if (node === undefined) return UNKNOWN_TYPE
  switch (node.kind) {
    case ts.SyntaxKind.UnknownKeyword:
      return payloadType("SpJsPayload", env)
    case ts.SyntaxKind.ObjectKeyword:
      return payloadType("SpJsObject", env)
    case ts.SyntaxKind.NumberKeyword:
      return preferReal ? PRIM_REAL : PRIM_INT
    case ts.SyntaxKind.BigIntKeyword:
      return PRIM_BIGINT
    case ts.SyntaxKind.BooleanKeyword:
      return PRIM_BOOL
    case ts.SyntaxKind.StringKeyword:
      return PRIM_STRING
    case ts.SyntaxKind.VoidKeyword:
      return PRIM_UNIT
    case ts.SyntaxKind.UndefinedKeyword:
      return undefinedType
    case ts.SyntaxKind.NullKeyword:
      return nullType
    case ts.SyntaxKind.TypePredicate:
      return PRIM_BOOL
  }
  if (ts.isFunctionTypeNode(node)) return await predicateType(ts, node, env)
  // JSDoc `number=` and `!number` add no value. The parameter itself records the optional part.
  if (ts.isParenthesizedTypeNode(node) || ts.isJSDocOptionalType(node) || ts.isJSDocNonNullableType(node)) return await lowerTypeNode(ts, node.type, env, preferReal)
  if (ts.isIndexedAccessTypeNode(node)) return await indexedType(ts, node, env, preferReal)
  if (ts.isArrayTypeNode(node)) {
    const elem = await lowerTypeNode(ts, node.elementType, env, preferReal)
    return { kind: "seq", elem: env.slotValues ? arraySlotType(elem, env.decls, env.materializeSlots) : elem }
  }
  if (ts.isTypeOperatorNode(node)) {
    if (node.operator === ts.SyntaxKind.KeyOfKeyword && ts.isTypeQueryNode(node.type)) {
      const value = queriedConst(ts, node.type, env)
      if (value === undefined || !ts.isObjectLiteralExpression(value)) return UNKNOWN_TYPE
      const keys = value.properties.map((p) => (p.name !== undefined ? propertyName(ts, p.name) : undefined))
      return keys.every((k) => k !== undefined) ? lowerFinite(keys, env, preferReal) : UNKNOWN_TYPE
    }
    const type = await lowerTypeNode(ts, node.type, env, preferReal)
    if (node.operator === ts.SyntaxKind.ReadonlyKeyword) return type
    const decl = node.operator === ts.SyntaxKind.KeyOfKeyword ? await recordDecl(type, env) : undefined
    return decl === undefined
      ? UNKNOWN_TYPE
      : lowerFinite(
          decl.fields.map((f) => f.name),
          env,
          preferReal
        )
  }
  if (ts.isTupleTypeNode(node)) {
    if (node.elements.some((el) => ts.isNamedTupleMember(el) && (el.questionToken !== undefined || el.dotDotDotToken !== undefined))) return UNKNOWN_TYPE
    return { kind: "tuple", elems: await mapAsync(node.elements, async (el) => await lowerTypeNode(ts, ts.isNamedTupleMember(el) ? el.type : el, env, preferReal)) }
  }
  if (ts.isLiteralTypeNode(node)) {
    if (node.literal.kind === ts.SyntaxKind.NullKeyword) return nullType
    const value = literalValue(ts, node)
    return value === undefined ? UNKNOWN_TYPE : lowerFinite([value], env, preferReal)
  }
  if (ts.isTypeReferenceNode(node)) return await checkTypeRef(ts, node, node.typeName, node.typeArguments ?? [], env, preferReal)
  if (ts.isUnionTypeNode(node)) return await mergeUnion(ts, node, await mapAsync(node.types, async (t) => await lowerTypeNode(ts, t, env, preferReal)), env, preferReal)
  if (ts.isIntersectionTypeNode(node)) {
    const brand = await primitiveBrandCarrier(ts, node, env.resolveBrand)
    if (brand !== undefined) return await lowerTypeNode(ts, brand, env, preferReal)
    if (node.types.length === 2 && node.types.some((t) => t.kind === ts.SyntaxKind.BigIntKeyword)) {
      const other = node.types.find(ts.isTypeReferenceNode)
      const alias = other && (await lowerTypeNode(ts, other, env, preferReal))
      if (alias?.kind === "named" && env.opaqueBigInts?.has(alias.name)) return PRIM_BIGINT
    }
    const groups = await mapAsync(node.types, async (t) => (await recordDecl(await lowerTypeNode(ts, t, env, preferReal), env))?.fields)
    if (!groups.every((g) => g !== undefined)) return UNKNOWN_TYPE
    const merged = intersectFields(groups)
    return merged === undefined ? UNKNOWN_TYPE : internRecord(merged, env, typeParamNames(ts, typeReferenceScope(node, env)))
  }
  if (ts.isTypeLiteralNode(node)) {
    const fields = await lowerMembers(ts, node.members, env, preferReal)
    return fields === undefined ? UNKNOWN_TYPE : internRecord(fields, env, typeParamNames(ts, typeReferenceScope(node, env)))
  }
  return UNKNOWN_TYPE
}

export const lowerTypeDeclaration = async (ts: TsModule, stmt: TypeDeclaration, env: TypeEnv, name: string): Promise<IrTypeDecl> => {
  if (ts.isEnumDeclaration(stmt)) return lowerEnum(ts, stmt, env, name)
  const typeParams = (stmt.typeParameters ?? []).map((tp) => tp.name.text)
  const record = (fields: readonly IrField[] | undefined): IrTypeDecl =>
    fields === undefined ? { kind: "alias", name, typeParams, target: UNKNOWN_TYPE } : { kind: "record", name, typeParams, fields: fieldLayouts([fields])[0]! }
  if (ts.isInterfaceDeclaration(stmt)) return record(await lowerInterfaceMembers(ts, stmt, env))
  const node = stmt.type
  if (env.opaqueBigInts?.has(name)) return { kind: "alias", name, typeParams, target: PRIM_BIGINT }
  if (ts.isTypeLiteralNode(node)) return record(await lowerMembers(ts, node.members, env, false))
  const target = ts.isUnionTypeNode(node)
    ? await mergeUnion(ts, node, await mapAsync(node.types, async (t) => await lowerTypeNode(ts, t, env)), env, false, { name, typeParams })
    : await lowerTypeNode(ts, node, env)
  const resolved = env.decls.get(name)
  if (resolved?.kind === "datatype") return resolved
  const values = await finiteTypeValues(target, env)
  if (values !== undefined) {
    const base = resolveTypeAlias(target, env.decls)
    if (base.kind === "prim" && base.name === "string") env.stringLiteralUnions.add(name)
    return { kind: "alias", name, typeParams, target: base, literalValues: values }
  }
  return { kind: "alias", name, typeParams, target }
}

export const registerTypeDecls = async (ts: TsModule, sf: TsSourceFile, env: TypeEnv): Promise<void> => {
  const visit = async (stmt: TsNode): Promise<void> => {
    const modelEnum = ts.isEnumDeclaration(stmt) && stmt.parent === sf
    if (!ts.isInterfaceDeclaration(stmt) && !ts.isTypeAliasDeclaration(stmt) && !modelEnum) {
      if (!ts.isTypeNode(stmt)) await forEachChildAsync(stmt, visit)
      return
    }
    const name = env.declarationName?.(stmt, stmt.name.text) ?? toDafnyIdent(stmt.name.text)
    if (stmt.parent !== sf) env.localTypeNames?.add(name)
    const current = env.declLoaders?.get(name)
    const loader = async (): Promise<IrTypeDecl> => await lowerTypeDeclaration(ts, stmt, env, name)
    if (env.declLoaders === undefined) env.decls.set(name, await loader())
    else if (current === undefined) env.declLoaders.set(name, loader)
    else env.declLoaders.set(name, async () => ({ kind: "alias", name, typeParams: [], target: UNKNOWN_TYPE }))
  }
  await visit(sf)
}

export const resolveTypeDecls = async (env: TypeEnv): Promise<void> => {
  for (const name of env.declLoaders?.keys() ?? []) await lookupTypeDecl(env, name)
}

/** Collect and lower all type, interface and enum declarations in a TypeScript source file. */
export const collectTypeDecls = async (ts: TsModule, sf: TsSourceFile, env: TypeEnv): Promise<void> => {
  await registerTypeDecls(ts, sf, env)
  await resolveTypeDecls(env)
}

export const irTypeToClass = (t: IrType): "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown" =>
  t.kind === "prim" ? (t.name === "unit" ? "unknown" : t.name === "nat" ? "int" : t.name) : t.kind === "seq" || t.kind === "set" || t.kind === "map" ? t.kind : "unknown"

/** Check whether a lowered type is equivalent to Dafny `real`. */
export const isRealType = (t: IrType): boolean => t.kind === "prim" && t.name === "real"

/** Check whether a lowered type is equivalent to Dafny `int` or `nat`. */
export const isIntLikeType = (t: IrType): boolean => t.kind === "prim" && (t.name === "int" || t.name === "nat")

/** Check whether a lowered type is a string or string-literal union alias. */
export const isStringLikeType = (t: IrType, env: TypeEnv): boolean => (t.kind === "prim" && t.name === "string") || (t.kind === "named" && env.stringLiteralUnions.has(t.name))

/** Check whether an AST subtree contains any non-integer numeric literal (triggering `real` inference). */
export const subtreeHasFloatLiteral = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isNumericLiteral(n) && (n.text.includes(".") || n.text.includes("e") || n.text.includes("E"))) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}
