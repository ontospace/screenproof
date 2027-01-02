import { readSmtModel, smtBoolean, smtInteger } from "../verify/smt-output"
import type { CompiledObligation, Obligation, Term } from "./terms"

type Value = boolean | bigint
const calculate = (t: Term, values: Map<string, Value>, bound: Map<string, Value>): Value | undefined => {
  const e = t.expr
  switch (e.kind) {
    case "unsupported":
      return undefined
    case "integer":
      return e.value
    case "symbol":
      return values.get(e.name)
    case "binding": {
      const v = calculate(e.value, values, bound)
      if (v !== undefined) bound.set(e.name, v)
      return v
    }
    case "not": {
      const v = calculate(e.inner, values, bound)
      return typeof v === "boolean" ? !v : undefined
    }
    case "ite": {
      const condition = calculate(e.test, values, bound)
      return typeof condition === "boolean" ? calculate(condition ? e.yes : e.no, values, bound) : undefined
    }
    case "binary": {
      const a = calculate(e.left, values, bound)
      const b = calculate(e.right, values, bound)
      if (a === undefined || b === undefined) return undefined
      if (e.op === "=") return a === b
      if (typeof a === "boolean" && typeof b === "boolean") {
        if (e.op === "and") return a && b
        if (e.op === "or") return a || b
        if (e.op === "=>") return !a || b
        return undefined
      }
      if (typeof a !== "bigint" || typeof b !== "bigint") return undefined
      switch (e.op) {
        case "+":
          return a + b
        case "-":
          return a - b
        case "*":
          return a * b
        case "<":
          return a < b
        case ">":
          return a > b
        case "<=":
          return a <= b
        case ">=":
          return a >= b
        default:
          return undefined
      }
    }
  }
}

/** Check an SMT model independently against the original term graph. */
export const replayObligation = (goal: Obligation, query: Extract<CompiledObligation, { ok: true }>, model?: string): string | undefined => {
  const values = new Map<string, Value>()
  const bound = new Map<string, Value>()
  for (const [id, { value }] of readSmtModel(model) ?? []) {
    const name = query.symbols.get(id)
    const scalar = smtBoolean(value) ?? smtInteger(value)
    if (name !== undefined && scalar !== undefined) values.set(name, scalar)
  }
  for (const requirement of goal.assume ?? []) if (calculate(requirement, values, bound) !== true) return undefined
  if (calculate(goal.ensure, values, bound) !== false) return undefined
  return [...values, ...bound].map(([k, val]) => k + " = " + String(val)).join(", ") || "Closed arithmetic expression evaluates to false."
}
