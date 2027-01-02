import { readSmtModel, readSmtString, smtReal } from "../../smt-output"
import { lineOf, unwrapExpr, type TsExpression, type TsNode } from "../../ast-utils"
import { formatIntLit, formatRealLit } from "../../auto-proof/smt-numbers"
import type { DataflowProgram } from "../../ts-dataflow"
import { decodeUtf16, jsString } from "./financial-model"

export { lineOf }

export interface FieldSchema {
  readonly name: string
  readonly type: "string" | "number" | "integer" | "enum" | "boolean"
  readonly nullable: boolean
  readonly optional: boolean
  readonly min?: number
  readonly max?: number
  readonly exMin?: boolean
  readonly exMax?: boolean
  readonly minLength?: number
  readonly maxLength?: number
  readonly isEmail?: boolean
  readonly enumValues?: readonly string[]
  readonly line: number
}

type Family = "zod" | "typebox" | "valibot"
type Fields = Omit<FieldSchema, "name" | "line">
interface SchemaDefinition {
  readonly fields: readonly FieldSchema[]
  readonly unsupported: readonly { field: string; line: number }[]
}

const namespace = async (program: DataflowProgram, e: TsExpression, depth = 0): Promise<Family | undefined> => {
  if (depth > 16 || !program.ts.isIdentifier(e)) return undefined
  const { ts } = program
  const symbol = await program.symbolOf(e)
  const decl = symbol?.declarations?.[0]
  if (decl && ts.isVariableDeclaration(decl) && decl.initializer && (decl.parent.flags & ts.NodeFlags.Const) !== 0)
    return await namespace(program, unwrapExpr(ts, decl.initializer), depth + 1)
  let cursor: TsNode | undefined = decl
  while (cursor && !ts.isImportDeclaration(cursor)) cursor = cursor.parent
  if (cursor && ts.isImportDeclaration(cursor) && ts.isStringLiteral(cursor.moduleSpecifier)) {
    const src = cursor.moduleSpecifier.text
    if (/^(?:zod|@zod\/zod)(?:\/|$)/.test(src)) return "zod"
    if (/^(?:@sinclair\/typebox|typebox)(?:\/|$)/.test(src)) return "typebox"
    if (/^valibot(?:\/|$)/.test(src)) return "valibot"
  }
  if (decl) return undefined
  return e.text === "z" ? "zod" : e.text === "Type" ? "typebox" : e.text === "v" ? "valibot" : undefined
}

const numberLiteral = (program: DataflowProgram, e: TsExpression | undefined): number | undefined => {
  if (!e) return undefined
  const { ts } = program
  const n = unwrapExpr(ts, e)
  if (ts.isNumericLiteral(n)) return Number.isFinite(Number(n.text)) ? Number(n.text) : undefined
  if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(n.operand))
    return Number.isFinite(Number(n.operand.text)) ? -Number(n.operand.text) : undefined
  return undefined
}

const constExpr = async (program: DataflowProgram, raw: TsExpression, depth = 0): Promise<TsExpression> => {
  const { ts } = program
  const expr = unwrapExpr(ts, raw)
  if (!ts.isIdentifier(expr) || depth > 20) return expr
  const declaration = (await program.symbolOf(expr))?.valueDeclaration
  return declaration && ts.isVariableDeclaration(declaration) && declaration.initializer && (declaration.parent.flags & ts.NodeFlags.Const) !== 0
    ? await constExpr(program, declaration.initializer, depth + 1)
    : expr
}

const objectFields = async (program: DataflowProgram, raw: TsExpression, depth = 0): Promise<Map<string, TsExpression> | undefined> => {
  const { ts } = program
  const expr = await constExpr(program, raw)
  if (!ts.isObjectLiteralExpression(expr) || depth > 24) return undefined
  const fields = new Map<string, TsExpression>()
  for (const p of expr.properties) {
    if (ts.isSpreadAssignment(p)) {
      const nested = await objectFields(program, p.expression, depth + 1)
      if (!nested) return undefined
      for (const [key, value] of nested) fields.set(key, value)
    } else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) fields.set(p.name.text, p.initializer)
    else if (ts.isShorthandPropertyAssignment(p)) {
      const d = (await program.checker.getShorthandAssignmentValueSymbol(p))?.valueDeclaration
      if (!d || !ts.isVariableDeclaration(d) || !d.initializer || (d.parent.flags & ts.NodeFlags.Const) === 0) return undefined
      fields.set(p.name.text, d.initializer)
    } else return undefined
  }
  return fields
}

const stringValues = async (program: DataflowProgram, raw: TsExpression): Promise<string[] | undefined> => {
  const e = await constExpr(program, raw)
  return program.ts.isArrayLiteralExpression(e) && e.elements.every(program.ts.isStringLiteral)
    ? e.elements.flatMap((v) => (program.ts.isStringLiteral(v) ? [v.text] : []))
    : undefined
}
const simple = (type: Fields["type"]): Fields => ({ type, optional: false, nullable: false })

const bounds = (field: Fields, mode: string, value: number | undefined): Fields | undefined => {
  if (mode === "int" || mode === "integer") return field.type === "number" ? { ...field, type: "integer" } : undefined
  if (mode === "email") return field.type === "string" ? { ...field, isEmail: true } : undefined
  if (mode === "nonempty" || mode === "nonEmpty") return field.type === "string" ? { ...field, minLength: Math.max(field.minLength ?? 0, 1) } : undefined
  if (mode === "optional" || mode === "nullable" || mode === "nullish")
    return { ...field, optional: field.optional || mode !== "nullable", nullable: field.nullable || mode !== "optional" }
  if ((mode === "nonnegative" || mode === "positive") && (field.type === "number" || field.type === "integer")) return bounds(field, mode === "positive" ? "gt" : "gte", 0)
  if (value === undefined || !Number.isFinite(value)) return undefined
  if (field.type === "string" && Number.isSafeInteger(value) && value >= 0) {
    if (mode === "min" || mode === "minLength") return { ...field, minLength: Math.max(field.minLength ?? 0, value) }
    if (mode === "max" || mode === "maxLength") return { ...field, maxLength: Math.min(field.maxLength ?? Infinity, value) }
    if (mode === "length") return { ...field, minLength: Math.max(field.minLength ?? 0, value), maxLength: Math.min(field.maxLength ?? Infinity, value) }
  }
  if (field.type === "number" || field.type === "integer") {
    if (["min", "minimum", "gte", "gt", "minValue", "exclusiveMinimum"].includes(mode)) {
      if (field.min !== undefined && field.min > value) return field
      const exMin = mode === "gt" || mode === "exclusiveMinimum" || (!!field.exMin && field.min === value)
      return { ...field, min: value, exMin }
    }
    if (["max", "maximum", "lte", "lt", "maxValue", "exclusiveMaximum"].includes(mode)) {
      if (field.max !== undefined && field.max < value) return field
      const exMax = mode === "lt" || mode === "exclusiveMaximum" || (!!field.exMax && field.max === value)
      return { ...field, max: value, exMax }
    }
  }
  return undefined
}

const parseOptions = async (p: DataflowProgram, field: Fields, expr: TsExpression | undefined): Promise<Fields | undefined> => {
  if (!expr) return field
  const opts = await objectFields(p, expr)
  if (!opts) return undefined
  let result: Fields | undefined = field
  for (const [key, value] of opts) {
    if (!result) return undefined
    const resolved = await constExpr(p, value)
    if (key === "format" && p.ts.isStringLiteral(resolved) && resolved.text === "email") result = bounds(result, "email", undefined)
    else if (key === "nullable" && resolved.kind === p.ts.SyntaxKind.TrueKeyword) result = bounds(result, key, undefined)
    else if (key !== "type" && key !== "enum" && key !== "description" && key !== "title" && key !== "default") result = bounds(result, key, numberLiteral(p, resolved))
  }
  return result
}

const parseField = async (p: DataflowProgram, raw: TsExpression, family: Family, depth = 0): Promise<Fields | undefined> => {
  if (depth > 32) return undefined
  const { ts } = p
  const e = await constExpr(p, raw)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined
  const method = e.expression.name.text
  const source = await constExpr(p, e.expression.expression)
  const args = e.arguments
  const from = await namespace(p, source)
  if (family === "zod" && from === undefined && ts.isCallExpression(source)) {
    const field = await parseField(p, source, family, depth + 1)
    return field ? bounds(field, method, numberLiteral(p, args[0] && (await constExpr(p, args[0])))) : undefined
  }
  if (from !== family) return undefined
  const normalized = method.toLowerCase()
  if (["string", "number", "integer", "boolean"].includes(normalized)) return await parseOptions(p, simple(normalized as Fields["type"]), args[0])
  if ((method === "enum" || method === "picklist") && args[0]) {
    const vals = await stringValues(p, args[0])
    return vals?.length ? { ...simple("enum"), enumValues: vals } : undefined
  }
  if (normalized === "literal" && args[0] && ts.isStringLiteral(args[0])) return { ...simple("enum"), enumValues: [args[0].text] }
  if (normalized === "union" && args[0]) {
    const list = await constExpr(p, args[0])
    if (!ts.isArrayLiteralExpression(list)) return undefined
    const vals: string[] = []
    let nullable = false
    for (const rawItem of list.elements) {
      const item = await constExpr(p, rawItem)
      if (
        ts.isCallExpression(item) &&
        ts.isPropertyAccessExpression(item.expression) &&
        ["null", "Null", "null_"].includes(item.expression.name.text) &&
        (await namespace(p, item.expression.expression)) === family
      )
        nullable = true
      else {
        const member = await parseField(p, item, family, depth + 1)
        if (member?.type !== "enum" || !member.enumValues) return undefined
        vals.push(...member.enumValues)
      }
    }
    return vals.length > 0 ? { ...simple("enum"), enumValues: vals, nullable } : undefined
  }
  if (["optional", "nullable", "nullish"].includes(normalized) && args[0]) {
    const inner = await parseField(p, args[0], family, depth + 1)
    return inner && bounds(inner, normalized, undefined)
  }
  if (method === "pipe" && args[0]) {
    let field = await parseField(p, args[0], family, depth + 1)
    for (const rawStep of args.slice(1)) {
      const step = await constExpr(p, rawStep)
      if (!field || !ts.isCallExpression(step) || !ts.isPropertyAccessExpression(step.expression) || (await namespace(p, step.expression.expression)) !== family) return undefined
      field = bounds(field, step.expression.name.text, numberLiteral(p, step.arguments[0] && (await constExpr(p, step.arguments[0]))))
    }
    return field
  }
  return undefined
}

export const lowerSchemaObject = async (p: DataflowProgram, sf: import("../../../lang/ts").SourceFile, n: TsExpression): Promise<SchemaDefinition | undefined> => {
  const { ts } = p
  const recognized = ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["object", "Object", "strictObject"].includes(n.expression.name.text)
  const family = recognized && ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) ? await namespace(p, n.expression.expression) : undefined
  const obj = ts.isObjectLiteralExpression(n) ? await objectFields(p, n) : undefined
  const jsonType = obj?.get("type")
  const jsonSchema = obj?.get("properties") && jsonType && ts.isStringLiteral(jsonType) && jsonType.text === "object" ? obj : undefined
  if (family === undefined && jsonSchema === undefined) return undefined
  const rawFields = family !== undefined && ts.isCallExpression(n) ? n.arguments[0] : jsonSchema?.get("properties")
  const shape = rawFields && (await objectFields(p, rawFields))
  const fields: FieldSchema[] = []
  const unsupported: { field: string; line: number }[] = []
  if (!shape) return { fields, unsupported: [{ field: "<dynamic object>", line: lineOf(sf, n) }] }
  const rawRequired = jsonSchema?.get("required")
  const required = rawRequired ? await stringValues(p, rawRequired) : []
  if (!required) unsupported.push({ field: "<dynamic required fields>", line: lineOf(sf, n) })
  for (const [name, value] of shape) {
    let lowered: Fields | undefined
    if (family !== undefined) lowered = await parseField(p, value, family)
    else {
      const options = await objectFields(p, value)
      const rawType = options?.get("type")
      const listed = options?.get("enum")
      const enumValues = listed && (await stringValues(p, listed))
      if (enumValues?.length) lowered = { ...simple("enum"), enumValues }
      else if (rawType && ts.isStringLiteral(rawType) && ["string", "number", "integer", "boolean"].includes(rawType.text))
        lowered = await parseOptions(p, simple(rawType.text as Fields["type"]), value)
      if (lowered) lowered = { ...lowered, optional: !required?.includes(name) }
    }
    if (lowered) fields.push({ ...lowered, name, line: lineOf(sf, value) })
    else unsupported.push({ field: name, line: lineOf(sf, value) })
  }
  return { fields, unsupported }
}

export const fmtNum = (n: number, useReal: boolean): string => (useReal ? formatRealLit(n) : formatIntLit(n))!
export const extractModelNum = (model: string | undefined, name: string): number | undefined => smtReal(readSmtModel(model)?.get(name)?.value)
export const smtStr = jsString
export const extractModelString = (model: string | undefined, name: string): string | undefined => decodeUtf16(readSmtString(model, name))
