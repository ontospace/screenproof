import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsSourceFile } from "../ast-utils"
import { runtimeValueType } from "./lower-record-expression"
import { lowerTypeNode, PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { immutableObjects, immutableSequences } from "./module-sequences"
import type { IntrinsicRef } from "./intrinsic-bindings"
import type { IrConst, IrExpr, IrType } from "./types"

type Constant = string | boolean | number | bigint

// Evaluate only closed primitive expressions. In particular, apply rounding at
// *each* JavaScript Number operation, before translating the value to the IR.
const binary = (ts: TsModule, op: import("../../lang/ts").SyntaxKind, a: Constant, b: Constant): Constant | undefined => {
  const k = ts.SyntaxKind
  if (op === k.PlusToken && (typeof a === "string" || typeof b === "string")) return String(a) + String(b)
  if (op === k.EqualsEqualsEqualsToken) return a === b
  if (op === k.ExclamationEqualsEqualsToken) return a !== b
  if (typeof a === "bigint" && typeof b === "bigint") {
    switch (op) {
      case k.PlusToken:
        return a + b
      case k.MinusToken:
        return a - b
      case k.AsteriskToken:
        return a * b
      case k.SlashToken:
        return b === 0n ? undefined : a / b
      case k.PercentToken:
        return b === 0n ? undefined : a % b
      default:
        return undefined
    }
  }
  if (typeof a !== "number" || typeof b !== "number") return undefined
  switch (op) {
    case k.PlusToken:
      return a + b
    case k.MinusToken:
      return a - b
    case k.AsteriskToken:
      return a * b
    case k.SlashToken:
      return a / b
    case k.PercentToken:
      return a % b
    case k.AsteriskAsteriskToken:
      return a ** b
    case k.LessThanLessThanToken:
      return a << b
    case k.GreaterThanGreaterThanToken:
      return a >> b
    case k.GreaterThanGreaterThanGreaterThanToken:
      return a >>> b
    case k.BarToken:
      return a | b
    case k.AmpersandToken:
      return a & b
    case k.CaretToken:
      return a ^ b
    case k.LessThanToken:
      return a < b
    case k.GreaterThanToken:
      return a > b
    case k.LessThanEqualsToken:
      return a <= b
    case k.GreaterThanEqualsToken:
      return a >= b
    default:
      return undefined
  }
}

const fold = (ts: TsModule, init: TsExpression, scope: ReadonlyMap<string, Constant>): Constant | undefined => {
  const e = unwrapExpr(ts, init)
  if (ts.isIdentifier(e)) return scope.get(e.text)
  if (ts.isNumericLiteral(e)) return Number(e.text)
  if (ts.isBigIntLiteral(e)) return BigInt(e.text.replace(/_|n$/g, ""))
  if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return e.text
  if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return e.kind === ts.SyntaxKind.TrueKeyword
  if (ts.isPrefixUnaryExpression(e)) {
    const v = fold(ts, e.operand, scope)
    if (v === undefined) return
    if (e.operator === ts.SyntaxKind.ExclamationToken) return !v
    if (e.operator === ts.SyntaxKind.MinusToken && (typeof v === "bigint" || typeof v === "number")) return -v
    if (e.operator === ts.SyntaxKind.PlusToken && typeof v === "number") return v
  }
  if (ts.isConditionalExpression(e)) {
    const c = fold(ts, e.condition, scope)
    if (c !== undefined) return fold(ts, c ? e.whenTrue : e.whenFalse, scope)
  }
  if (ts.isBinaryExpression(e)) {
    const a = fold(ts, e.left, scope)
    if (a === undefined) return
    if (e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return a && fold(ts, e.right, scope)
    if (e.operatorToken.kind === ts.SyntaxKind.BarBarToken) return a || fold(ts, e.right, scope)
    const b = fold(ts, e.right, scope)
    if (b !== undefined) return binary(ts, e.operatorToken.kind, a, b)
  }
  return undefined
}

const literal = (v: Constant): Pick<IrConst, "type" | "value"> => {
  if (typeof v === "boolean") return { type: PRIM_BOOL, value: { kind: "bool", value: v } }
  if (typeof v === "string") return { type: PRIM_STRING, value: { kind: "string", value: v } }
  if (typeof v === "bigint") return { type: PRIM_BIGINT, value: { kind: "int", value: Number(v), raw: String(v) } }
  if (Number.isSafeInteger(v) && !Object.is(v, -0)) return { type: PRIM_INT, value: { kind: "int", value: v } }
  return { type: PRIM_REAL, value: { kind: "real", value: v, raw: Object.is(v, -0) ? "-0.0" : String(v) } }
}

/** Integer bounds on closed Number values attached to resolved constant bindings. */
export const constantIntegerBounds = (constants: readonly IrConst[]): ReadonlyMap<string, readonly [bigint, bigint]> => {
  const bounds = new Map<string, readonly [bigint, bigint]>()
  for (const { name, value } of constants) {
    // Lowered BigInt literals have a raw spelling. Negative zero and
    // fractional or unsafe Numbers use a real literal instead.
    if (value.kind === "int" && value.raw === undefined && Number.isSafeInteger(value.value)) {
      const exact = BigInt(value.value)
      bounds.set(name, [exact, exact])
    }
  }
  return bounds
}

const closedTupleArray = (ts: TsModule, items: readonly TsExpression[], scope: ReadonlyMap<string, Constant>): Pick<IrConst, "type" | "value"> | undefined => {
  const firstNode = unwrapExpr(ts, items[0]!)
  if (!ts.isArrayLiteralExpression(firstNode) || firstNode.elements.length === 0) return undefined
  const arity = firstNode.elements.length
  const elemTypes: IrType[] = []
  const tuples: IrExpr[] = []
  for (let i = 0; i < items.length; i++) {
    const node = unwrapExpr(ts, items[i]!)
    if (!ts.isArrayLiteralExpression(node) || node.elements.length !== arity) return undefined
    if (node.elements.some((el) => ts.isOmittedExpression(el) || ts.isSpreadElement(el))) return undefined
    const elems: IrExpr[] = []
    for (let j = 0; j < arity; j++) {
      const v = fold(ts, node.elements[j]!, scope)
      if (v === undefined || (typeof v === "number" && (!Number.isSafeInteger(v) || Object.is(v, -0)))) return undefined
      const lit = literal(v)
      if (i === 0) elemTypes.push(lit.type)
      else {
        const prev = elemTypes[j]!
        if (prev.kind !== lit.type.kind || (prev.kind === "prim" && lit.type.kind === "prim" && prev.name !== lit.type.name)) return undefined
      }
      elems.push(lit.value)
    }
    tuples.push({ kind: "tuple", elems })
  }
  return { type: { kind: "seq", elem: { kind: "tuple", elems: elemTypes } }, value: { kind: "seq", elems: tuples } }
}

const closedRecordConstant = async (
  ts: TsModule,
  decl: import("../../lang/ts").VariableDeclaration,
  init: import("../../lang/ts").ObjectLiteralExpression,
  scope: ReadonlyMap<string, Constant>,
  env: TypeEnv | undefined
): Promise<Pick<IrConst, "type" | "value"> | undefined> => {
  if (!env || !decl.type) return undefined
  const rawType = await lowerTypeNode(ts, decl.type, env)
  const resolved = resolveTypeAlias(rawType, env.decls)
  if (resolved.kind !== "named") return undefined
  const typeDecl = env.decls.get(resolved.name)
  if (!typeDecl || typeDecl.kind !== "record" || typeDecl.typeParams.length > 0) return undefined
  const values = new Map<string, Pick<IrConst, "type" | "value">>()
  for (const prop of init.properties) {
    if (!ts.isPropertyAssignment(prop)) return undefined
    const key = ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name) ? prop.name.text : undefined
    if (key === undefined || values.has(key)) return undefined
    const v = fold(ts, prop.initializer, scope)
    if (v === undefined || (typeof v === "number" && (!Number.isSafeInteger(v) || Object.is(v, -0)))) return undefined
    values.set(key, literal(v))
  }
  const fields: { name: string; value: IrExpr }[] = []
  for (const field of typeDecl.fields) {
    if (field.ownKey !== undefined) return undefined
    const got = values.get(field.name)
    if (!got) return undefined
    const ft = resolveTypeAlias(field.type, env.decls)
    if (ft.kind !== "prim" || got.type.kind !== "prim" || ft.runtime !== got.type.runtime) return undefined
    if (ft.name !== got.type.name && !(ft.name === "real" && got.type.name === "int")) return undefined
    fields.push({ name: field.name, value: got.value })
    values.delete(field.name)
  }
  if (values.size > 0) return undefined
  return { type: rawType, value: { kind: "record", typeName: typeDecl.name, fields } }
}

export const lowerConstants = async (
  ts: TsModule,
  sf: TsSourceFile,
  hint?: (declaration: import("../../lang/ts").VariableDeclaration, value: IrType) => IrType | undefined | Promise<IrType | undefined>,
  binding?: (e: TsExpression) => string | undefined | Promise<string | undefined>,
  intrinsic?: (e: TsExpression) => IntrinsicRef | undefined | Promise<IntrinsicRef | undefined>,
  env?: TypeEnv
): Promise<IrConst[]> => {
  const scope = new Map<string, Constant>()
  const result: IrConst[] = []
  const sequences = binding && (await immutableSequences(ts, sf, binding, intrinsic))
  const objects = binding && (await immutableObjects(ts, sf, binding, intrinsic))
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt) || !(stmt.declarationList.flags & ts.NodeFlags.Const)) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer) continue
      const items = sequences?.get(d)
      if (items?.length) {
        const tupleArray = closedTupleArray(ts, items, scope)
        if (tupleArray) {
          result.push({ name: d.name.text, line: lineOf(sf, d), ...tupleArray })
          continue
        }
        // Closed primitive elements cannot alias a mutable input. Literal
        // construction and non-escape establish that every slot is present.
        const elements = items.map((item) => fold(ts, item, scope))
        const first = elements[0]
        if (first === undefined || elements.some((item) => typeof item !== typeof first || (typeof item === "number" && (!Number.isSafeInteger(item) || Object.is(item, -0)))))
          continue
        result.push({
          name: d.name.text,
          line: lineOf(sf, d),
          type: { kind: "seq", elem: literal(first).type },
          value: { kind: "seq", elems: elements.map((item) => literal(item!).value) },
        })
        continue
      }
      const obj = objects?.get(d)
      if (obj) {
        const rec = await closedRecordConstant(ts, d, obj, scope, env)
        if (rec) {
          result.push({ name: d.name.text, line: lineOf(sf, d), ...rec })
          continue
        }
      }
      const value = fold(ts, d.initializer, scope)
      if (value === undefined || (typeof value === "number" && !Number.isFinite(value))) continue
      scope.set(d.name.text, value)
      const lowered = literal(value)
      const modeled = await hint?.(d, runtimeValueType(lowered.value, lowered.type))
      const type = modeled === undefined || modeled.kind === "literal" ? lowered.type : modeled
      result.push({ name: d.name.text, line: lineOf(sf, d), value: lowered.value, type })
    }
  }
  return result
}
