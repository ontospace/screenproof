import { appendText, asConstant, encode, equal, FALSE, floatIsNaN, literal, not, op, or, TRUE, type Scalar, type Term } from "../hydration/terms"
import type { TsModule } from "../ast-utils"
import { constant, nullish, opaque, scalar, thrown, type State, type Value } from "./model"

export const truth = (value: Value): Term | undefined => {
  if (nullish(value)) return FALSE
  if (value.kind === "opaque" || value.kind === "throw") return undefined
  if (value.kind !== "scalar") return TRUE
  const term = value.term
  const known = asConstant(term)
  if (known !== undefined) return literal(Boolean(known))
  if (term.sort === "Bool") return term
  if (term.sort === "Float64") return not(or(floatIsNaN(term), equal(term, literal(0))))
  return not(equal(term, literal(term.sort === "String" ? "" : 0n)))
}

export const strictEqual = (left: Value, right: Value): Term | undefined => {
  if (left.kind === "opaque" || left.kind === "throw" || right.kind === "opaque" || right.kind === "throw") return undefined
  if (left.kind === "scalar" && right.kind === "scalar") return equal(left.term, right.term)
  if (left.kind !== right.kind) return FALSE
  if (nullish(left)) return TRUE
  if (left.kind === "record" && right.kind === "record") return literal(left.id === right.id)
  if (left.kind === "function" && right.kind === "function") return literal(left.id === right.id)
  if (left.kind === "element" && right.kind === "element") return literal(left.id === right.id)
  if (left.kind === "input-record" && right.kind === "input-record" && left.label === right.label) return TRUE
  if (left.kind === "builtin" && right.kind === "builtin" && !left.receiver && !right.receiver && left.name === right.name) return TRUE
  // Distinct input property paths can still alias the same object or function.
  return undefined
}

export const jsString = (value: Value): Term | undefined => {
  if (value.kind === "null") return literal("null")
  if (value.kind === "undefined") return literal("undefined")
  if (value.kind !== "scalar") return undefined
  if (value.term.sort === "String") return value.term
  const known = asConstant(value.term)
  if (known !== undefined) return literal(String(known))
  if (value.term.sort === "Bool") return op("String", "ite", (flag, yes, no) => (flag ? yes : no), value.term, literal("true"), literal("false"))
  return undefined
}

export const knownInState = (state: State, value: Value): Scalar | undefined => {
  const known = constant(value)
  if (known !== undefined || value.kind !== "scalar") return known
  for (const condition of state.conditions) {
    if (condition.kind !== "operation" || condition.code !== "=") continue
    const [left, right] = condition.args
    if (left && right) {
      const key = encode(value.term)
      if (key === encode(left) && right.kind === "constant") return right.value
      if (key === encode(right) && left.kind === "constant") return left.value
    }
  }
  return undefined
}

const isString = (value: Value): boolean => value.kind === "scalar" && value.term.sort === "String"

const num = (value: Value): Term | undefined => {
  if (value.kind === "scalar" && value.term.sort === "Float64") return value.term
  if (value.kind === "null") return literal(0)
  if (value.kind === "undefined") return literal(NaN)
  const known = constant(value)
  if (known !== undefined && typeof known !== "bigint") return literal(Number(known))
  if (value.kind === "scalar" && value.term.sort === "Bool") return op("Float64", "ite", (flag, yes, no) => (flag ? yes : no), value.term, literal(1), literal(0))
  return undefined
}

const numericOp = (ts: TsModule, kind: number, a: Term, b: Term): Term | undefined => {
  const k = ts.SyntaxKind
  switch (kind) {
    case k.PlusToken:
      return op("Float64", "fp.add", (x, y) => Number(x) + Number(y), a, b)
    case k.MinusToken:
      return op("Float64", "fp.sub", (x, y) => Number(x) - Number(y), a, b)
    case k.AsteriskToken:
      return op("Float64", "fp.mul", (x, y) => Number(x) * Number(y), a, b)
    case k.SlashToken:
      return op("Float64", "fp.div", (x, y) => Number(x) / Number(y), a, b)
    case k.LessThanToken:
      return op("Bool", "fp.lt", (x, y) => Number(x) < Number(y), a, b)
    case k.LessThanEqualsToken:
      return op("Bool", "fp.leq", (x, y) => Number(x) <= Number(y), a, b)
    case k.GreaterThanToken:
      return op("Bool", "fp.gt", (x, y) => Number(x) > Number(y), a, b)
    case k.GreaterThanEqualsToken:
      return op("Bool", "fp.geq", (x, y) => Number(x) >= Number(y), a, b)
  }
  const x = asConstant(a)
  const y = asConstant(b)
  if (typeof x !== "number" || typeof y !== "number") return undefined
  switch (kind) {
    case k.PercentToken:
      return literal(x % y)
    case k.AsteriskAsteriskToken:
      return literal(x ** y)
    case k.AmpersandToken:
      return literal(x & y)
    case k.BarToken:
      return literal(x | y)
    case k.CaretToken:
      return literal(x ^ y)
    case k.LessThanLessThanToken:
      return literal(x << y)
    case k.GreaterThanGreaterThanToken:
      return literal(x >> y)
    case k.GreaterThanGreaterThanGreaterThanToken:
      return literal(x >>> y)
    default:
      return undefined
  }
}

export const binary = (ts: TsModule, left: Value, kind: number, right: Value): Value => {
  const k = ts.SyntaxKind
  if (kind === k.EqualsEqualsEqualsToken || kind === k.ExclamationEqualsEqualsToken) {
    const eq = strictEqual(left, right)
    return eq ? scalar(kind === k.EqualsEqualsEqualsToken ? eq : not(eq)) : opaque("Strict equality depends on unresolved values.")
  }
  if (kind === k.EqualsEqualsToken || kind === k.ExclamationEqualsToken) {
    const a = constant(left)
    const b = constant(right)
    const possible =
      left.kind === "opaque" || right.kind === "opaque" || left.kind === "throw" || right.kind === "throw"
        ? undefined
        : nullish(left) || nullish(right)
          ? literal(nullish(left) && nullish(right))
          : a !== undefined && b !== undefined
            ? literal(a == b)
            : left.kind === "scalar" && right.kind === "scalar" && left.term.sort === right.term.sort
              ? equal(left.term, right.term)
              : undefined
    return possible ? scalar(kind === k.EqualsEqualsToken ? possible : not(possible)) : opaque("Loose equality requires unresolved coercion.")
  }
  if (kind === k.PlusToken && (isString(left) || isString(right))) {
    const a = jsString(left)
    const b = jsString(right)
    return a && b ? scalar(appendText(a, b)) : opaque("String concatenation has an unresolved coercion.")
  }
  if (kind === k.LessThanToken || kind === k.GreaterThanToken || kind === k.LessThanEqualsToken || kind === k.GreaterThanEqualsToken) {
    if (isString(left) && isString(right) && left.kind === "scalar" && right.kind === "scalar") {
      const less = (a: Term, b: Term) => op("Bool", "str.<", (x, y) => String(x) < String(y), a, b)
      const [a, b] = [left.term, right.term]
      return scalar(kind === k.LessThanToken ? less(a, b) : kind === k.GreaterThanToken ? less(b, a) : kind === k.LessThanEqualsToken ? not(less(b, a)) : not(less(a, b)))
    }
  }
  const a = num(left)
  const b = num(right)
  const result = a && b && numericOp(ts, kind, a, b)
  return result ? scalar(result) : opaque(`The ${k[kind]} operand or coercion has no execution model.`)
}

export const unary = (ts: TsModule, kind: number, input: Value): Value => {
  const k = ts.SyntaxKind
  if (kind === k.ExclamationToken) {
    const result = truth(input)
    return result ? scalar(not(result)) : opaque("Negation depends on an unresolved value.")
  }
  if (kind === k.PlusToken || kind === k.MinusToken || kind === k.TildeToken) {
    const value = constant(input)
    if (typeof value === "bigint") {
      if (kind === k.PlusToken) return thrown("Unary plus is invalid for a BigInt.")
      return scalar(literal(kind === k.MinusToken ? -value : ~value))
    }
    const term = num(input)
    if (term && kind === k.PlusToken) return scalar(term)
    if (term && kind === k.MinusToken) return scalar(op("Float64", "fp.neg", (x) => -Number(x), term))
    if (term?.kind === "constant" && kind === k.TildeToken) return scalar(literal(~Number(term.value)))
  }
  return opaque(`The ${k[kind]} operator has no execution model for this value.`)
}

export const typeofValue = (value: Value): Value => {
  switch (value.kind) {
    case "scalar":
      return scalar(literal(value.term.sort === "Bool" ? "boolean" : value.term.sort === "Float64" ? "number" : value.term.sort === "Int" ? "bigint" : "string"))
    case "undefined":
      return scalar(literal("undefined"))
    case "function":
      return scalar(literal("function"))
    case "builtin":
      return value.name.includes(".") || value.name.startsWith("input:") ? scalar(literal("function")) : opaque("Cannot classify this namespace value with typeof.")
    case "opaque":
      return value
    default:
      return scalar(literal("object"))
  }
}
