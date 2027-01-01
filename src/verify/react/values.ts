import { mapAsync } from "../../lang/ts/async"
import type { Choice, Operator, Primitive, RunState, Value } from "./model"
import { done, fork, literal } from "./model"

export const valueKey = (v: Value): string => {
  switch (v.kind) {
    case "literal":
      return `lit:${typeof v.value}:${Object.is(v.value, -0) ? "-0" : JSON.stringify(String(v.value))}`
    case "atom":
      return `atom:${v.id}`
    case "calc":
      return `op:${v.op}(${v.args.map(valueKey).join(",")})`
    case "state-read":
    case "context-read":
      return valueKey(v.current)
    case "api":
      return `api:${v.name}:${v.owner === undefined ? "" : JSON.stringify(v.owner) + ":"}${v.receiver === undefined ? "" : valueKey(v.receiver)}`
    case "setter":
      return `setter:${v.slot}`
    case "list":
      return `list:${v.id}`
    case "component":
      return `component:${v.id}`
    default:
      return `${v.kind}:${v.id}`
  }
}

export const concrete = (v: Value): Value => {
  if (v.kind === "state-read" || v.kind === "context-read") return concrete(v.current)
  if (v.kind !== "calc") return v
  return compute(v.op, v.args.map(concrete)) ?? v
}

const referenceTypes = new Set<Value["kind"]>(["heap", "function", "jsx", "resource", "promise", "setter", "api", "component", "list"])
export const isReference = (v: Value): boolean => referenceTypes.has(v.kind)

const sameLiteral = (op: Operator, a: Primitive, b: Primitive): boolean | undefined => {
  if (op === "same") return Object.is(a, b)
  if (op === "===" || op === "!==") return (a === b) === (op === "===")
  // Abstract equality between primitives uses JS coercions, without invoking user code.
  if (op === "==" || op === "!=") {
    return (a == b) === (op === "==")
  }
  return undefined
}

const binary = (op: Operator, a: Primitive, b: Primitive): Primitive => {
  if (op === "and") return Boolean(a) && Boolean(b)
  if (op === "or") return Boolean(a) || Boolean(b)
  const eq = sameLiteral(op, a, b)
  if (eq !== undefined) return eq
  if (op === "+" && (typeof a === "string" || typeof b === "string")) return String(a) + String(b)
  const x = a as number
  const y = b as number
  switch (op) {
    case "+":
      return x + y
    case "-":
      return x - y
    case "*":
      return x * y
    case "/":
      return x / y
    case "%":
      return x % y
    case "**":
      return x ** y
    case "<":
      return x < y
    case "<=":
      return x <= y
    case ">":
      return x > y
    case ">=":
      return x >= y
    case "|":
      return x | y
    case "&":
      return x & y
    case "^":
      return x ^ y
    default:
      return undefined
  }
}

const unary = (op: Operator, v: Primitive): Primitive => {
  switch (op) {
    case "!":
      return !v
    case "truth":
      return Boolean(v)
    case "nullish":
      return v === null || v === undefined
    case "typeof":
      return typeof v
    case "-":
      return -(v as number)
    case "+":
      return +(v as number)
    case "abs":
      return Math.abs(v as number)
    case "trunc":
      return Math.trunc(v as number)
    case "floor":
      return Math.floor(v as number)
    case "ceil":
      return Math.ceil(v as number)
    case "finite":
      return Number.isFinite(v)
    case "integer":
      return Number.isInteger(v)
    case "safe":
      return Number.isSafeInteger(v)
    case "string":
      return String(v)
    default:
      return undefined
  }
}

const equality = (op: Operator, a: Value, b: Value): boolean | undefined => {
  if (a.kind === "literal" && b.kind === "literal") return sameLiteral(op, a.value, b.value)
  if (isReference(a) && isReference(b)) return (valueKey(a) === valueKey(b)) === (op !== "!==" && op !== "!=")
  if ((op === "same" || op === "===" || op === "!==") && ((a.kind === "literal" && isReference(b)) || (b.kind === "literal" && isReference(a)))) return op === "!=="
  if (op === "same" || op === "===" || op === "!==") {
    const symbolMismatch = (x: Value, y: Value) => x.kind === "api" && x.name.startsWith("symbol:") && y.kind === "atom" && y.type !== "unknown"
    if (symbolMismatch(a, b) || symbolMismatch(b, a)) return op === "!=="
  }
  if (valueKey(a) === valueKey(b)) {
    if (op === "same") return true
    if (a.kind === "atom" && (a.nullable?.present ?? a.type) !== "number" && (a.nullable?.present ?? a.type) !== "unknown") return op !== "!==" && op !== "!="
  }
  if (a.kind === "atom" && b.kind === "literal" && a.type !== "unknown" && (op === "same" || op === "===" || op === "!==") && typeof b.value !== a.type) return op === "!=="
  if (b.kind === "atom" && a.kind === "literal") return equality(op, b, a)
  return undefined
}

const equalOps: ReadonlySet<Operator> = new Set(["same", "===", "!==", "==", "!="])
export const compute = (op: Operator, args: readonly Value[]): Value | undefined => {
  const [a, b] = args
  if (a === undefined) return undefined
  if (b !== undefined && equalOps.has(op)) {
    const eq = equality(op, a, b)
    if (eq !== undefined) return literal(eq)
  }
  if (b !== undefined && (op === "<" || op === ">") && a.kind === "atom" && (a.type === "number" || a.type === "string") && valueKey(a) === valueKey(b)) return literal(false)
  if (a.kind === "literal" && (b === undefined || b.kind === "literal")) {
    try {
      return literal(b === undefined ? unary(op, a.value) : binary(op, a.value, b.value))
    } catch {
      return undefined
    }
  }
  if (isReference(a)) {
    switch (op) {
      case "!":
        return literal(false)
      case "truth":
        return literal(true)
      case "nullish":
        return literal(false)
      case "typeof":
        if (a.kind === "api" && a.name.startsWith("symbol:")) return literal("symbol")
        return literal(a.kind === "function" || a.kind === "api" || a.kind === "setter" || a.kind === "component" ? "function" : "object")
    }
  }
  if (op === "nullish" && a.kind === "calc") return literal(false)
  if (a.kind === "atom" && a.type !== "unknown") {
    if (op === "nullish") return literal(false)
    if (op === "typeof" && a.type !== "object") return literal(a.type)
    if ((a.type === "object" || a.type === "function") && (op === "!" || op === "truth")) return literal(op === "truth")
  }
  return undefined
}

export const calc = (op: Operator, ...args: Value[]): Value => compute(op, args) ?? { kind: "calc", op, args }
export const ownStateReads = (value: Value, slot: string): boolean =>
  (value.kind === "state-read" && value.slot === slot) || (value.kind === "calc" && value.args.some((v) => ownStateReads(v, slot)))
export const substitute = async (value: Value, slot: string, current: Value, readPath: (base: Value, path: readonly string[]) => Value | Promise<Value>): Promise<Value> => {
  if (value.kind === "state-read") return value.slot === slot ? await readPath(current, value.path ?? []) : value
  if (value.kind === "calc") return calc(value.op, ...(await mapAsync(value.args, async (a) => await substitute(a, slot, current, readPath))))
  return value
}

export const atomLeaves = (v: Value): readonly Extract<Value, { kind: "atom" }>[] => {
  if (v.kind === "atom") return [v]
  if (v.kind === "state-read" || v.kind === "context-read") return atomLeaves(v.current)
  if (v.kind === "calc") return v.args.flatMap(atomLeaves)
  if (v.kind === "api" && v.receiver !== undefined) return atomLeaves(v.receiver)
  return []
}
export const hasOpaque = (v: Value): boolean => atomLeaves(v).some((a) => a.origin === "opaque")

const predicate = (raw: Value): Choice => {
  const test = concrete(raw)
  if (test.kind === "calc" && test.op === "!") {
    const p = predicate(test.args[0]!)
    return { test: p.test, positive: !p.positive }
  }
  if (test.kind === "calc" && (test.op === "!==" || test.op === "!=")) {
    return { test: calc(test.op === "!==" ? "===" : "==", ...test.args), positive: false }
  }
  if (test.kind === "calc" && test.op === "truth" && test.args[0]?.kind === "atom" && test.args[0].type === "boolean") {
    return { test: test.args[0], positive: true }
  }
  return { test, positive: true }
}

const equivalentEquality = (a: Value, b: Value): boolean => {
  if (a.kind !== "calc" || b.kind !== "calc" || a.op !== b.op || !equalOps.has(a.op)) return false
  return valueKey(a.args[0]!) === valueKey(b.args[1]!) && valueKey(a.args[1]!) === valueKey(b.args[0]!)
}

const scalarConstraint = (c: Choice): { readonly value: Value; readonly literal: Primitive; readonly positive: boolean } | undefined => {
  const { test } = c
  if (test.kind !== "calc" || !["===", "same"].includes(test.op)) return undefined
  const [a, b] = test.args
  if (a?.kind === "literal" && b !== undefined) return { value: b, literal: a.value, positive: c.positive }
  if (b?.kind === "literal" && a !== undefined) return { value: a, literal: b.value, positive: c.positive }
  return undefined
}

interface NumericBound {
  readonly subject: Value
  readonly low: boolean
  readonly strict: boolean
  readonly value: number
  readonly excludesNaN: boolean
}

export const numericTerm = (raw: Value): boolean => {
  const v = concrete(raw)
  if (v.kind === "literal") return typeof v.value === "number"
  if (v.kind === "atom") return v.type === "number"
  return v.kind === "calc" && ["+", "-", "*", "/", "%", "abs", "trunc", "floor", "ceil"].includes(v.op) && v.args.every(numericTerm)
}

const relational = (condition: Choice): NumericBound | undefined => {
  const { test, positive } = condition
  if (test.kind !== "calc" || !["<", "<=", ">", ">="].includes(test.op)) return undefined
  const [left, right] = test.args.map(concrete)
  if (left === undefined || right === undefined) return undefined
  const direct = right.kind === "literal" && typeof right.value === "number"
  const endpoint = direct ? right : left
  const subject = direct ? left : right
  if (endpoint.kind !== "literal" || typeof endpoint.value !== "number" || Number.isNaN(endpoint.value) || !numericTerm(subject)) return undefined
  const lower = test.op === ">" || test.op === ">="
  const strict = test.op === "<" || test.op === ">"
  return { subject, low: (direct === lower) === positive, strict: strict === positive, value: endpoint.value, excludesNaN: positive }
}

const nextFloat = (() => {
  const bits = new DataView(new ArrayBuffer(8))
  return (n: number): number => {
    if (n === Infinity) return Infinity
    if (n === 0) return Number.MIN_VALUE
    bits.setFloat64(0, n)
    bits.setBigUint64(0, bits.getBigUint64(0) + (n > 0 ? 1n : -1n))
    return bits.getFloat64(0)
  }
})()

const numericConstraintsCompatible = (constraints: Iterable<Choice>, candidate: Choice): boolean => {
  const bound = relational(candidate)
  if (bound === undefined) return true
  const id = valueKey(bound.subject)
  const others = [...constraints].map(relational).filter((b): b is NumericBound => b !== undefined && valueKey(b.subject) === id)
  if (!bound.excludesNaN && others.every((b) => !b.excludesNaN)) return true
  let minimum = -Infinity
  let maximum = Infinity
  for (const row of [bound, ...others]) {
    if (row.low) {
      if (row.strict && row.value === Infinity) return false
      minimum = Math.max(minimum, row.strict ? nextFloat(row.value) : row.value)
    } else {
      if (row.strict && row.value === -Infinity) return false
      maximum = Math.min(maximum, row.strict ? -nextFloat(-row.value) : row.value)
    }
  }
  return minimum <= maximum
}

/** Correlate repeated predicates and exact equality tests on the same lowered value. */
export const possible = (choices: ReadonlyMap<string, Choice>, input: Choice): boolean => {
  const id = valueKey(input.test)
  const existing = choices.get(id)
  if (existing !== undefined) return existing.positive === input.positive
  const eq = scalarConstraint(input)
  for (const path of choices.values()) {
    if (equivalentEquality(path.test, input.test) && path.positive !== input.positive) return false
    const established = scalarConstraint(path)
    if (eq !== undefined && valueKey(eq.value) === (established === undefined ? undefined : valueKey(established.value))) {
      // Strict numeric equality cannot distinguish signed zero. Object.is can.
      if (eq.literal === 0 && established?.literal === 0) continue
      const same = Object.is(eq.literal, established?.literal)
      if (established?.positive === true && eq.positive !== same) return false
      if (established?.positive === false && eq.positive && same) return false
    }
  }
  return numericConstraintsCompatible(choices.values(), input)
}

export const truth = (v: Value): Value => {
  const x = concrete(v)
  if (x.kind === "calc" && ["!", "truth", "nullish", "same", "==", "===", "!=", "!==", "<", ">", "<=", ">=", "finite", "integer", "safe"].includes(x.op)) return x
  if (x.kind === "atom" && x.type === "boolean") return x
  return calc("truth", x)
}

export const choose = (s: RunState, value: Value, mode: "truth" | "nullish" = "truth") => {
  const mark = (v: Value): void => {
    if (v.kind === "context-read") s.contextControls.add(v.context)
    else if (v.kind === "calc") v.args.forEach(mark)
  }
  mark(value)
  const test = predicate(mode === "truth" ? truth(value) : calc("nullish", concrete(value)))
  const raw = concrete(test.test)
  if (raw.kind === "literal") return done(s, Boolean(raw.value) === test.positive)
  return [true, false].flatMap((positive) => {
    const next = { test: test.test, positive: positive === test.positive }
    if (!possible(s.choices, next)) return []
    const ss = fork(s)
    ss.choices.set(valueKey(next.test), next)
    return done(ss, positive)
  })
}

export const knownSame = (a: Value, b: Value): boolean | undefined => {
  const result = compute("same", [concrete(a), concrete(b)])
  return result?.kind === "literal" ? Boolean(result.value) : undefined
}

export const literalString = (v: Value): string | undefined => {
  const x = concrete(v)
  return x.kind === "literal" ? String(x.value) : undefined
}
