// Lowers TypeScript types, interfaces, unions, tuples, and collections to Dafny IR types.
import type { TsModule, TsNode, TsSourceFile } from "./../ast-utils"
import type { IrField, IrType, IrTypeDecl, IrVariant } from "./types"

export interface TypeEnv {
  readonly decls: Map<string, IrTypeDecl>
  readonly opaqueTypes: Set<string>
  readonly typeHints: Map<string, "nat" | "int" | "real">
  readonly realVars: Set<string>
  readonly stringLiteralUnions: Set<string>
}

export const createTypeEnv = (): TypeEnv => ({
  decls: new Map(),
  opaqueTypes: new Set(),
  typeHints: new Map(),
  realVars: new Set(),
  stringLiteralUnions: new Set(),
})

const PRIM_INT: IrType = { kind: "prim", name: "int" }
const PRIM_REAL: IrType = { kind: "prim", name: "real" }
const PRIM_BOOL: IrType = { kind: "prim", name: "bool" }
const PRIM_STRING: IrType = { kind: "prim", name: "string" }
const PRIM_UNIT: IrType = { kind: "prim", name: "unit" }
const UNKNOWN_TYPE: IrType = { kind: "unknown" }

const toDafnyIdent = (name: string): string => {
  const cleaned = name.replace(/[^A-Za-z0-9_]/g, "_")
  return cleaned.length === 0 ? "T" : /^[0-9]/.test(cleaned) ? `T_${cleaned}` : cleaned
}

const capitalize = (s: string): string => (s.length === 0 ? "V" : `${s[0]!.toUpperCase()}${s.slice(1)}`)

const isNullOrUndefined = (ts: TsModule, node: import("typescript").TypeNode): boolean =>
  node.kind === ts.SyntaxKind.UndefinedKeyword || node.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(node) && node.literal.kind === ts.SyntaxKind.NullKeyword)

const extractLiteralValue = (ts: TsModule, node: import("typescript").TypeNode): string | number | boolean | undefined => {
  if (!ts.isLiteralTypeNode(node)) return undefined
  const lit = node.literal
  if (ts.isStringLiteral(lit)) return lit.text
  if (ts.isNumericLiteral(lit)) return Number(lit.text)
  if (lit.kind === ts.SyntaxKind.TrueKeyword) return true
  if (lit.kind === ts.SyntaxKind.FalseKeyword) return false
  if (ts.isPrefixUnaryExpression(lit) && lit.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(lit.operand)) return -Number(lit.operand.text)
  return undefined
}

const getPropName = (ts: TsModule, name: import("typescript").PropertyName): string | undefined => {
  if (ts.isIdentifier(name)) return name.text
  if (ts.isStringLiteral(name) || ts.isNumericLiteral(name)) return name.text
  return undefined
}

const lowerMembers = (ts: TsModule, members: readonly import("typescript").TypeElement[], env: TypeEnv, preferReal: boolean): readonly IrField[] => {
  const fields: IrField[] = []
  for (const m of members) {
    if (!ts.isPropertySignature(m) || m.type === undefined) continue
    const name = getPropName(ts, m.name)
    if (name === undefined) continue
    const baseType = lowerTypeNode(ts, m.type, env, preferReal)
    const optional = m.questionToken !== undefined
    fields.push({ name, type: optional && baseType.kind !== "option" ? { kind: "option", inner: baseType } : baseType, ...(optional ? { optional: true } : {}) })
  }
  return fields
}

const lowerTypeRef = (ts: TsModule, node: import("typescript").TypeReferenceNode, env: TypeEnv, preferReal: boolean): IrType => {
  const rawName = ts.isIdentifier(node.typeName) ? node.typeName.text : node.typeName.getText()
  const args = node.typeArguments ?? []
  const arg0 = args[0] !== undefined ? lowerTypeNode(ts, args[0], env, preferReal) : UNKNOWN_TYPE
  const arg1 = args[1] !== undefined ? lowerTypeNode(ts, args[1], env, preferReal) : UNKNOWN_TYPE

  if (rawName === "Array" || rawName === "ReadonlyArray") return { kind: "seq", elem: arg0 }
  if (rawName === "Set" || rawName === "ReadonlySet") return { kind: "set", elem: arg0 }
  if (rawName === "Map" || rawName === "ReadonlyMap") return { kind: "map", key: arg0, value: arg1 }
  if (rawName === "Record") return { kind: "map", key: arg0.kind === "unknown" ? PRIM_STRING : arg0, value: arg1 }
  if (rawName === "Readonly") return arg0
  if (rawName === "Partial") return lowerPartialRef(ts, args[0], env, preferReal)
  if (rawName === "Promise") return arg0
  if (rawName === "Option" && args.length === 1) return { kind: "option", inner: arg0 }
  if (rawName === "Result" && args.length === 2) return { kind: "result", ok: arg0, err: arg1 }
  if (rawName === "number") return preferReal ? PRIM_REAL : PRIM_INT
  if (rawName === "boolean") return PRIM_BOOL
  if (rawName === "string") return PRIM_STRING
  if (rawName === "bigint") return PRIM_INT

  const loweredArgs = args.map((a) => lowerTypeNode(ts, a, env, preferReal))
  return loweredArgs.length > 0 ? { kind: "named", name: toDafnyIdent(rawName), typeArgs: loweredArgs } : { kind: "named", name: toDafnyIdent(rawName) }
}

const lowerPartialRef = (ts: TsModule, arg: import("typescript").TypeNode | undefined, env: TypeEnv, preferReal: boolean): IrType => {
  if (arg === undefined) return { kind: "map", key: PRIM_STRING, value: UNKNOWN_TYPE }
  if (ts.isTypeReferenceNode(arg) && ts.isIdentifier(arg.typeName)) {
    const target = env.decls.get(arg.typeName.text)
    if (target?.kind === "record") {
      const partialName = `Partial_${target.name}`
      if (!env.decls.has(partialName)) {
        env.decls.set(partialName, {
          kind: "record",
          name: partialName,
          typeParams: target.typeParams,
          fields: target.fields.map((f) => ({ name: f.name, type: f.type.kind === "option" ? f.type : { kind: "option", inner: f.type }, optional: true })),
        })
      }
      return { kind: "named", name: partialName }
    }
  }
  return { kind: "map", key: PRIM_STRING, value: lowerTypeNode(ts, arg, env, preferReal) }
}

const lowerUnionType = (ts: TsModule, node: import("typescript").UnionTypeNode, env: TypeEnv, preferReal: boolean): IrType => {
  const nullable = node.types.some((t) => isNullOrUndefined(ts, t))
  const nonNull = node.types.filter((t) => !isNullOrUndefined(ts, t))
  if (nonNull.length === 0) return { kind: "option", inner: UNKNOWN_TYPE }
  if (nonNull.length === 1) {
    const inner = lowerTypeNode(ts, nonNull[0]!, env, preferReal)
    return nullable ? (inner.kind === "option" ? inner : { kind: "option", inner }) : inner
  }
  const lits = nonNull.map((t) => extractLiteralValue(ts, t))
  if (lits.every((v) => v !== undefined)) {
    const first = lits[0]
    const base: IrType = typeof first === "string" ? PRIM_STRING : typeof first === "boolean" ? PRIM_BOOL : preferReal ? PRIM_REAL : PRIM_INT
    return nullable ? { kind: "option", inner: base } : base
  }
  return nullable ? { kind: "option", inner: UNKNOWN_TYPE } : UNKNOWN_TYPE
}

/** Lower a single TypeScript `TypeNode` into an `IrType`. */
export const lowerTypeNode = (ts: TsModule, node: import("typescript").TypeNode | undefined, env: TypeEnv, preferReal = false): IrType => {
  if (node === undefined) return UNKNOWN_TYPE
  if (ts.isParenthesizedTypeNode(node)) return lowerTypeNode(ts, node.type, env, preferReal)
  if (node.kind === ts.SyntaxKind.NumberKeyword) return preferReal ? PRIM_REAL : PRIM_INT
  if (node.kind === ts.SyntaxKind.BigIntKeyword) return PRIM_INT
  if (node.kind === ts.SyntaxKind.BooleanKeyword) return PRIM_BOOL
  if (node.kind === ts.SyntaxKind.StringKeyword) return PRIM_STRING
  if (node.kind === ts.SyntaxKind.VoidKeyword || node.kind === ts.SyntaxKind.UndefinedKeyword || node.kind === ts.SyntaxKind.NeverKeyword) return PRIM_UNIT
  if (node.kind === ts.SyntaxKind.NullKeyword) return { kind: "option", inner: UNKNOWN_TYPE }
  if (node.kind === ts.SyntaxKind.AnyKeyword || node.kind === ts.SyntaxKind.UnknownKeyword) return UNKNOWN_TYPE
  if (ts.isArrayTypeNode(node)) return { kind: "seq", elem: lowerTypeNode(ts, node.elementType, env, preferReal) }
  if (ts.isTypeOperatorNode(node)) return lowerTypeNode(ts, node.type, env, preferReal)
  if (ts.isTupleTypeNode(node)) {
    const elems = node.elements.map((el) => lowerTypeNode(ts, ts.isNamedTupleMember(el) ? el.type : el, env, preferReal))
    return { kind: "tuple", elems }
  }
  if (ts.isLiteralTypeNode(node)) {
    const val = extractLiteralValue(ts, node)
    if (typeof val === "string") return PRIM_STRING
    if (typeof val === "boolean") return PRIM_BOOL
    if (typeof val === "number") return Number.isInteger(val) && !preferReal ? PRIM_INT : PRIM_REAL
    return UNKNOWN_TYPE
  }
  if (ts.isTypeReferenceNode(node)) return lowerTypeRef(ts, node, env, preferReal)
  if (ts.isUnionTypeNode(node)) return lowerUnionType(ts, node, env, preferReal)
  if (ts.isTypeLiteralNode(node)) {
    const fields = lowerMembers(ts, node.members, env, preferReal)
    const anonName = `Rec_${fields.map((f) => f.name).join("_") || "Empty"}`
    if (!env.decls.has(anonName)) env.decls.set(anonName, { kind: "record", name: anonName, typeParams: [], fields })
    return { kind: "named", name: anonName }
  }
  return UNKNOWN_TYPE
}

const findDiscriminatorTag = (ts: TsModule, members: readonly import("typescript").TypeLiteralNode[]): string | undefined => {
  const candidates = ["kind", "type", "tag", "_tag", "status", "op"]
  for (const key of candidates) {
    const ok = members.every((m) => {
      const prop = m.members.find((el): el is import("typescript").PropertySignature => ts.isPropertySignature(el) && getPropName(ts, el.name) === key)
      return prop?.type !== undefined && extractLiteralValue(ts, prop.type) !== undefined
    })
    if (ok) return key
  }
  return undefined
}

const lowerDiscriminatedUnion = (ts: TsModule, name: string, typeParams: readonly string[], node: import("typescript").UnionTypeNode, env: TypeEnv): IrTypeDecl | undefined => {
  const lits: import("typescript").TypeLiteralNode[] = []
  for (const t of node.types) {
    if (!ts.isTypeLiteralNode(t)) return undefined
    lits.push(t)
  }
  if (lits.length < 2) return undefined
  const tagField = findDiscriminatorTag(ts, lits)
  if (tagField === undefined) return undefined
  const variants: IrVariant[] = []
  const used = new Set<string>()
  for (const lit of lits) {
    const prop = lit.members.find((el): el is import("typescript").PropertySignature => ts.isPropertySignature(el) && getPropName(ts, el.name) === tagField)
    if (prop === undefined || prop.type === undefined) continue
    const tagVal = String(extractLiteralValue(ts, prop.type) ?? "Variant")
    let ctor = `${name}_${capitalize(toDafnyIdent(tagVal))}`
    while (used.has(ctor)) ctor = `${ctor}_`
    used.add(ctor)
    const fields = lowerMembers(
      ts,
      lit.members.filter((el) => !(ts.isPropertySignature(el) && getPropName(ts, el.name) === tagField)),
      env,
      false
    )
    variants.push({ name: ctor, tag: tagVal, fields })
  }
  return { kind: "datatype", name, typeParams, variants, tagField }
}

const lowerTypeAlias = (ts: TsModule, stmt: import("typescript").TypeAliasDeclaration, env: TypeEnv): IrTypeDecl => {
  const name = toDafnyIdent(stmt.name.text)
  const typeParams = (stmt.typeParameters ?? []).map((tp) => tp.name.text)
  const t = stmt.type
  if (ts.isTypeLiteralNode(t)) {
    return { kind: "record", name, typeParams, fields: lowerMembers(ts, t.members, env, false) }
  }
  if (ts.isUnionTypeNode(t)) {
    const disc = lowerDiscriminatedUnion(ts, name, typeParams, t, env)
    if (disc !== undefined) return disc
    const lits = t.types.map((m) => extractLiteralValue(ts, m))
    if (lits.length > 0 && lits.every((v) => v !== undefined)) {
      const literalValues = lits.filter((v): v is string | number | boolean => v !== undefined)
      const allStrings = literalValues.every((v) => typeof v === "string")
      if (allStrings) env.stringLiteralUnions.add(name)
      const target: IrType = allStrings
        ? PRIM_STRING
        : literalValues.every((v) => typeof v === "boolean")
          ? PRIM_BOOL
          : literalValues.every((v) => typeof v === "number" && Number.isInteger(v))
            ? PRIM_INT
            : PRIM_REAL
      return { kind: "alias", name, typeParams, target, literalValues }
    }
  }
  return { kind: "alias", name, typeParams, target: lowerTypeNode(ts, t, env) }
}

const lowerEnum = (ts: TsModule, stmt: import("typescript").EnumDeclaration, _env: TypeEnv): IrTypeDecl => {
  const name = toDafnyIdent(stmt.name.text)
  const variants: IrVariant[] = stmt.members.map((m) => ({
    name: `${name}_${capitalize(toDafnyIdent(ts.isIdentifier(m.name) ? m.name.text : m.name.getText()))}`,
    fields: [],
  }))
  return { kind: "datatype", name, typeParams: [], variants }
}

/** Collect all type, interface, and enum declarations from a TypeScript source file into `env`. */
export const collectTypeDecls = (ts: TsModule, sf: TsSourceFile, env: TypeEnv): void => {
  for (const stmt of sf.statements) {
    if (ts.isInterfaceDeclaration(stmt)) {
      const name = toDafnyIdent(stmt.name.text)
      const typeParams = (stmt.typeParameters ?? []).map((tp) => tp.name.text)
      env.decls.set(name, { kind: "record", name, typeParams, fields: lowerMembers(ts, stmt.members, env, false) })
    } else if (ts.isTypeAliasDeclaration(stmt)) {
      const decl = lowerTypeAlias(ts, stmt, env)
      env.decls.set(decl.name, decl)
    } else if (ts.isEnumDeclaration(stmt)) {
      const decl = lowerEnum(ts, stmt, env)
      env.decls.set(decl.name, decl)
    }
  }
}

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
      return "int"
  }
}
