import { canonicalizeDbm, createInitialDbm, getBound, isDbmEmpty, setBound } from "../../check/timing/dbm"
import { noReplay, numeric, truth, type Value } from "./replay-values"
import type { IrExpr, IrType } from "./types"

export type Scope = Map<string, Value>
type Evaluate = (e: IrExpr, scope: Scope) => Value
type Quant = Extract<IrExpr, { kind: "quant" }>
type Point = { column: number; offset: number }

const inBinderDomain = (value: Value, type: IrType | undefined, element: boolean): boolean => {
  if (type?.kind === "literal") return value === type.value
  if (type && type.kind !== "prim") return noReplay()
  if (type?.runtime === "bigint") return typeof value === "bigint"
  if (type?.name === "string") return typeof value === "string"
  if (type?.name === "bool") return typeof value === "boolean"
  // Type refinements bind real collection keys, including NaN and fractions.
  // A user-written int quantifier still ranges over mathematical integers.
  if (element && type?.name === "int" && !type.mathematical) return typeof value === "number"
  if (type?.name === "real" || type?.name === "unit") return noReplay()
  if (typeof value !== "number" || !Number.isInteger(value)) return false
  if (!Number.isSafeInteger(value)) return noReplay()
  return type?.name !== "nat" || value >= 0
}

const replayFiniteKeys = (variables: Quant["vars"], guard: IrExpr | undefined, body: IrExpr, scope: Scope, evaluate: Evaluate, all: boolean, element: boolean): boolean => {
  if (!guard) return noReplay()
  const domains: Extract<IrExpr, { kind: "binop" }>[] = []
  const search = (e: IrExpr): void => {
    if (e.kind !== "binop") return
    if (e.op === "&&") {
      search(e.left)
      search(e.right)
    } else if (e.op === "in") domains.push(e)
  }
  search(guard)
  const passiveProjection = (e: IrExpr): boolean =>
    e.kind === "var" ||
    e.kind === "result" ||
    (e.kind === "field" && passiveProjection(e.target)) ||
    (e.kind === "old" && passiveProjection(e.expr)) ||
    (element && e.kind === "index" && e.index.kind === "var" && passiveProjection(e.target))
  const range = (name: string, env: Scope): Iterable<Value> => {
    for (const domain of domains) {
      if (domain.left.kind !== "var" || domain.left.name !== name || !passiveProjection(domain.right)) continue
      try {
        const collection = evaluate(domain.right, env)
        if (collection instanceof Map && collection.size < 8192) return collection.keys()
        if (collection instanceof Set && collection.size < 8192) return collection.values()
        // Model-generated record refinements quantify over exactly the own
        // enumerable strings, including entries whose value is undefined.
        if (element && collection && typeof collection === "object" && !(collection instanceof Map) && !(collection instanceof Set) && !Array.isArray(collection))
          return Object.keys(collection)
      } catch {
        continue
      }
    }
    return noReplay()
  }
  const visit = (i: number, env: Scope): boolean => {
    const binding = variables[i]
    if (!binding) return truth(evaluate(body, env))
    const values = binding.type?.kind === "prim" && binding.type.name === "bool" ? [false, true] : range(binding.name, env)
    for (const value of values) {
      if (inBinderDomain(value, binding.type, element) && visit(i + 1, new Map(env).set(binding.name, value)) !== all) return !all
    }
    return all
  }
  return visit(0, scope)
}

/** Bound the entire integer range where the guard can be true. Projecting
 * the closed DBM handles dependent ranges such as 0 <= i <= j < length.
 * With incomplete bounds only a false forall or true exists is conclusive. */
export const replayQuantifier = (e: Quant, scope: Scope, evaluate: Evaluate): boolean => {
  const all = e.quantifier === "forall"
  const variables = [...e.vars]
  let body = e.body
  while (body.kind === "quant" && body.quantifier === e.quantifier) {
    variables.push(...body.vars)
    body = body.body
  }
  if (variables.length > 32) return noReplay()
  const guard = body.kind === "binop" && body.op === (all ? "==>" : "&&") ? body.left : undefined
  const outer = new Map(scope)
  if (new Set(variables.map((variable) => variable.name)).size !== variables.length) return noReplay()
  for (const variable of variables) outer.delete(variable.name)
  const keyRefinement = !!e.elementRefinement && guard?.kind === "binop" && guard.op === "in"
  if (keyRefinement || variables.some(({ type }) => type && (type.kind !== "prim" || type.runtime === "bigint" || !["int", "nat"].includes(type.name)))) {
    return replayFiniteKeys(variables, guard, body, outer, evaluate, all, keyRefinement)
  }
  const columns = new Map<string, number>()
  const dbm = createInitialDbm(variables.length)
  dbm.values.fill(Infinity)
  for (let i = 0; i < dbm.size; i++) setBound(dbm, i, i, { v: 0, strict: false })
  for (const [i, v] of variables.entries()) {
    columns.set(v.name, i + 1)
    if (v.type?.kind === "prim" && v.type.name === "nat") setBound(dbm, 0, i + 1, { v: 0, strict: false })
  }
  const point = (expr: IrExpr): Point | undefined => {
    if (expr.kind === "var" && columns.has(expr.name)) return { column: columns.get(expr.name)!, offset: 0 }
    try {
      const offset = numeric(evaluate(expr, outer))
      // Reserve enough mantissa for every simple path in the matrix.
      if (Number.isSafeInteger(offset) && Math.abs(offset) < 2 ** 40) return { column: 0, offset }
    } catch {
      return undefined
    }
    return undefined
  }
  const edge = (a: Point, b: Point, strict: boolean) => {
    const v = b.offset - a.offset - (strict ? 1 : 0)
    if (v < getBound(dbm, a.column, b.column).v) setBound(dbm, a.column, b.column, { v, strict: false })
  }
  const collect = (expr: IrExpr): void => {
    if (expr.kind !== "binop") return
    if (expr.op === "&&") {
      collect(expr.left)
      collect(expr.right)
      return
    }
    const x = point(expr.left),
      y = point(expr.right)
    if (!x || !y) return
    if (expr.op === "<" || expr.op === "<=" || expr.op === "==") edge(x, y, expr.op === "<")
    if (expr.op === ">" || expr.op === ">=" || expr.op === "==") edge(y, x, expr.op === ">")
  }
  if (guard) collect(guard)
  canonicalizeDbm(dbm)
  if (isDbmEmpty(dbm)) return all
  const visit = (index: number, env: Scope): boolean => {
    const v = variables[index]
    if (!v) return truth(evaluate(body, env))
    const i = index + 1
    let lo = -getBound(dbm, 0, i).v,
      hi = getBound(dbm, i, 0).v
    for (let j = 1; j < i; j++) {
      const n = numeric(env.get(variables[j - 1]!.name))
      lo = Math.max(lo, n - getBound(dbm, j, i).v)
      hi = Math.min(hi, n + getBound(dbm, i, j).v)
    }
    const complete = Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && hi - lo < 8192
    const samples = complete
      ? Array.from({ length: Math.max(0, hi - lo + 1) }, (_, k) => lo + k)
      : [...new Set([-1, 0, 1, 2, lo, hi])].filter((x) => Number.isSafeInteger(x) && x >= lo && x <= hi)
    for (const n of samples) if (visit(index + 1, new Map(env).set(v.name, n)) !== all) return !all
    return complete ? all : noReplay()
  }
  return visit(0, outer)
}
