import type { IrExpr, IrFunction } from "./types"

type Primitive = string | number | boolean

const literal = (e: IrExpr): Primitive | undefined => {
  if (e.kind === "string" || e.kind === "bool") return e.value
  if (e.kind === "int" && Number.isSafeInteger(e.value) && e.raw === undefined) return e.value
  if (e.kind === "unop" && e.op === "-") {
    const value = literal(e.expr)
    if (typeof value === "number") return -value
  }
  return undefined
}

const evaluate = (e: IrExpr, values: ReadonlyMap<string, Primitive>): Primitive | undefined => {
  const constant = literal(e)
  if (constant !== undefined) return constant
  if (e.kind === "var") return values.get(e.name)
  if (e.kind === "len") {
    const value = evaluate(e.target, values)
    return typeof value === "string" ? value.length : undefined
  }
  if (e.kind === "call" && e.name === "IsSafeInt" && e.args.length === 1) {
    const value = evaluate(e.args[0]!, values)
    return value !== undefined ? Number.isSafeInteger(value) : undefined
  }
  if (e.kind === "unop" && e.op === "!") {
    const arg = evaluate(e.expr, values)
    return typeof arg === "boolean" ? !arg : undefined
  }
  if (e.kind !== "binop") return undefined
  const left = evaluate(e.left, values)
  const right = evaluate(e.right, values)
  if (left === undefined || right === undefined) return undefined
  if (e.op === "==" || e.op === "!=") return e.op === "==" ? left === right : left !== right
  if (typeof left === "boolean" && typeof right === "boolean") {
    if (e.op === "&&") return left && right
    if (e.op === "||") return left || right
    if (e.op === "==>") return !left || right
    if (e.op === "<==>") return left === right
  }
  if (typeof left === "number" && typeof right === "number") {
    if (e.op === "<") return left < right
    if (e.op === "<=") return left <= right
    if (e.op === ">") return left > right
    if (e.op === ">=") return left >= right
  }
  return undefined
}

/** A concrete inhabitant discharges feasibility without a quantified Dafny model search. */
export const hasPreconditionWitness = (fn: IrFunction): boolean => {
  const candidates = new Map<string, Primitive[]>()
  for (const p of fn.params) {
    if (p.type.kind !== "prim") return false
    if (p.type.name === "bool") candidates.set(p.name, [false, true])
    else if (p.type.name === "string") candidates.set(p.name, [""])
    else if (p.type.name === "int" || p.type.name === "nat") candidates.set(p.name, p.type.name === "nat" ? [0, 1] : [0, 1, -1])
    else return false
  }
  const add = (e: IrExpr, other: IrExpr): void => {
    if (e.kind !== "var") return
    const value = literal(other)
    const domain = candidates.get(e.name)
    const type = fn.params.find((param) => param.name === e.name)?.type
    if (domain === undefined || value === undefined || typeof domain[0] !== typeof value || domain.includes(value)) return
    if (type?.kind === "prim" && type.name === "nat" && typeof value === "number" && value < 0) return
    domain.unshift(value)
  }
  const collect = (e: IrExpr): void => {
    if (e.kind !== "binop") return
    if (e.op === "&&" || e.op === "||") {
      collect(e.left)
      collect(e.right)
    } else {
      add(e.left, e.right)
      add(e.right, e.left)
    }
  }
  fn.requires.forEach(collect)
  const entries = [...candidates]
  const values = new Map<string, Primitive>()
  let budget = 64
  const search = (index: number): boolean => {
    if (budget <= 0) return false
    const entry = entries[index]
    if (entry === undefined) {
      budget -= 1
      return fn.requires.every((requirement) => evaluate(requirement, values) === true)
    }
    return entry[1].some((value) => {
      values.set(entry[0], value)
      return search(index + 1)
    })
  }
  return search(0)
}
