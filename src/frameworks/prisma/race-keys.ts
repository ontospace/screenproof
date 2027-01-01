import { unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import { accessOf, constInitializer, nodeKey, sourceValueOf, stableAccess } from "../db/source-identity"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import type { KeyObject, KeyPredicate, RaceKey } from "./race-terms"
import type { PrismaModelSchema } from "./schema"

export class UnmodeledPrisma extends Error {}
const fail = (reason: string): never => {
  throw new UnmodeledPrisma(reason)
}

const stableObjectUntil = (prog: DataflowProgram, expr: import("typescript").Identifier, init: TsExpression): boolean => {
  const { ts } = prog
  if (expr.getSourceFile() !== init.getSourceFile()) return false
  const receiver = stableAccess(prog, expr)
  if (receiver === undefined) return false
  const belongs = (raw: TsExpression): boolean => {
    let base = unwrapExpr(ts, raw)
    for (;;) {
      if (stableAccess(prog, base) === receiver) return true
      const access = accessOf(prog, base)
      if (access === undefined) return false
      base = unwrapExpr(ts, access.object)
    }
  }
  let changed = false
  const visit = (node: import("typescript").Node): void => {
    if (changed || node.getEnd() <= init.getEnd() || node.getStart() >= expr.getStart()) return
    if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment && belongs(node.left))
      changed = true
    else if (ts.isDeleteExpression(node) && belongs(node.expression)) changed = true
    else if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      ts.isIdentifier(node.expression.expression) &&
      node.expression.expression.text === "Object" &&
      ["assign", "defineProperty", "defineProperties", "setPrototypeOf"].includes(node.expression.name.text) &&
      node.arguments[0] !== undefined &&
      belongs(node.arguments[0])
    )
      changed = true
    else ts.forEachChild(node, visit)
  }
  visit(expr.getSourceFile())
  return !changed
}

export const prismaObject = (prog: DataflowProgram, raw: TsExpression | undefined, visited = new Set<string>()): ReadonlyMap<string, TsExpression> => {
  if (raw === undefined) return new Map()
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  if (ts.isIdentifier(expr)) {
    const init = constInitializer(prog, expr)
    const key = nodeKey(expr)
    if (init !== undefined && !visited.has(key)) {
      if (!stableObjectUntil(prog, expr, init)) return fail(`Prisma object ${expr.text} can change before its use`)
      return prismaObject(prog, init, new Set([...visited, key]))
    }
  }
  if (!ts.isObjectLiteralExpression(expr)) return fail(`dynamic Prisma object ${expr.getText()}`)
  const out = new Map<string, TsExpression>()
  for (const p of expr.properties) {
    if (ts.isSpreadAssignment(p)) {
      for (const [key, val] of prismaObject(prog, p.expression, visited)) out.set(key, val)
    } else if (ts.isShorthandPropertyAssignment(p)) out.set(p.name.text, p.name)
    else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteralLike(p.name))) out.set(p.name.text, p.initializer)
    else return fail(`unresolved Prisma property ${p.getText()}`)
  }
  return out
}

export const prismaKey = (prog: DataflowProgram, raw: TsExpression): RaceKey => {
  const expr = unwrapExpr(prog.ts, raw)
  if (prog.ts.isVoidExpression(expr) || (prog.ts.isIdentifier(expr) && expr.text === "undefined" && prog.symbolOf(expr)?.valueDeclaration === undefined)) {
    return { kind: "undefined" }
  }
  const value = sourceValueOf(prog, expr)
  return value.kind === "evaluation" ? fail(`dynamic Prisma key ${value.label}`) : value
}

export const createValues = (prog: DataflowProgram, raw: TsExpression | undefined, readKey: (v: TsExpression) => RaceKey, fields?: ReadonlySet<string>): KeyObject => {
  const out = new Map<string, RaceKey>()
  for (const [key, v] of prismaObject(prog, raw)) {
    if (fields !== undefined && !fields.has(key)) continue
    const val = readKey(v)
    if (val.kind !== "undefined") out.set(key, val)
  }
  return out
}

const keyFilter = (prog: DataflowProgram, field: string, raw: TsExpression, readKey: (v: TsExpression) => RaceKey): KeyPredicate => {
  const x = unwrapExpr(prog.ts, raw)
  if (!prog.ts.isObjectLiteralExpression(x)) return { kind: "equal", field, value: readKey(x) }
  const obj = prismaObject(prog, x)
  return {
    kind: "and",
    args: [...obj].map(([key, value]) => {
      if (key === "equals") return { kind: "equal", field, value: readKey(value) }
      if (key === "not") return { kind: "not", inner: keyFilter(prog, field, value, readKey) }
      if ((key === "in" || key === "notIn") && prog.ts.isArrayLiteralExpression(value)) {
        const inner = { kind: "or" as const, args: value.elements.map((e) => ({ kind: "equal" as const, field, value: readKey(e) })) }
        return key === "in" ? inner : { kind: "not", inner }
      }
      return fail(`unsupported Prisma equality filter ${key}`)
    }),
  }
}

export const lookupPredicate = (
  prog: DataflowProgram,
  raw: TsExpression | undefined,
  readKey: (v: TsExpression) => RaceKey,
  schema: PrismaModelSchema | undefined
): KeyPredicate => ({
  kind: "and",
  args: [...prismaObject(prog, raw)].map(([key, value]) => {
    if (key === "AND" || key === "OR" || key === "NOT") {
      const expr = unwrapExpr(prog.ts, value)
      const parts = prog.ts.isArrayLiteralExpression(expr) ? expr.elements : [expr]
      const nodes = parts.map((p) => lookupPredicate(prog, p, readKey, schema))
      return key === "NOT" ? { kind: "and", args: nodes.map((inner) => ({ kind: "not", inner })) } : { kind: key === "AND" ? "and" : "or", args: nodes }
    }
    const fields = schema?.compositeUniques.find((c) => c.name === key)?.fields
    const parts = fields ?? (schema === undefined && key.includes("_") && prog.ts.isObjectLiteralExpression(value) ? key.split("_") : undefined)
    if (parts !== undefined) {
      const values = prismaObject(prog, value)
      if (parts.some((part) => !values.has(part)) || parts.length !== values.size) return fail(`incomplete Prisma composite key ${key}`)
      return { kind: "and", args: parts.map((field) => keyFilter(prog, field, values.get(field)!, readKey)) }
    }
    return keyFilter(prog, key, value, readKey)
  }),
})

export const predicateFields = (where: KeyPredicate): readonly string[] => {
  if (where.kind === "equal") return [where.field]
  if (where.kind === "not") return predicateFields(where.inner)
  return where.args.flatMap(predicateFields)
}

export const uniqueFieldsOf = (where: KeyPredicate): readonly string[] | undefined =>
  where.kind === "equal" && where.value.kind !== "undefined"
    ? [where.field]
    : where.kind === "and" && where.args.length > 0 && where.args.every((arg) => arg.kind === "equal" && arg.value.kind !== "undefined")
      ? where.args.flatMap(predicateFields)
      : undefined
