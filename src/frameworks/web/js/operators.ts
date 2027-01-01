import { exactIntegerText } from "./exact-integer"
import type { SyntaxKind } from "../../../lang/ts"
import { bool, concrete, intrinsic, isKind, nullish, num, scalar, unknown, type Model, type State, type Value } from "./model"
import {
  and,
  arithmetic,
  compare,
  constant,
  choose,
  inputTerm,
  integerArithmetic,
  integerCompare,
  negate,
  not,
  truthNumber,
  xor,
  type Arithmetic,
  type Bool,
  type Comparison,
  type Num,
} from "./numeric"

export const truth = (model: Model, state: State, value: Value): Bool | undefined => {
  if (isKind(value, "bool")) return value.term
  if (isKind(value, "number")) return truthNumber(value.term)
  if (isKind(value, "integer")) return integerCompare("!=", value.term, constant<bigint>(0n))
  if (concrete(value) || isKind(value, "weak-missing")) return constant<boolean>(Boolean(scalar(value)))
  if (isKind(value, "text")) {
    const key = `${value.id}:nonempty`
    const prior = state.externals.get(key)
    if (isKind(prior, "bool")) return prior.term
    const b = inputTerm<boolean>({ id: `b${model.id()}`, name: value.name, sort: "bool", textId: value.id })
    state.externals.set(key, bool(b))
    return b
  }
  if (isKind(value, "unknown") || isKind(value, "exception")) return undefined
  return constant<boolean>(true)
}

const definiteType = (v: Value): string | undefined => {
  if (isKind(v, "number")) return "number"
  if (isKind(v, "integer")) return "bigint"
  if (isKind(v, "bool")) return "boolean"
  if (isKind(v, "text")) return "string"
  if (isKind(v, "weak-missing")) return "undefined"
  if (isKind(v, "function") || isKind(v, "intrinsic")) return "function"
  if (isKind(v, "unknown") || isKind(v, "exception")) return undefined
  return typeof v
}

export const toNumber = (model: Model, state: State, value: Value, op: "Number" | "parseFloat" | "parseInt" = "Number", radix?: number): Num | undefined => {
  if (op === "Number" && isKind(value, "number")) return value.term
  if (op === "Number" && isKind(value, "bool")) return choose(value.term, constant<number>(1), constant<number>(0))
  if (concrete(value) || isKind(value, "weak-missing")) {
    const x = scalar(value)
    if (typeof x === "symbol") return undefined
    if (op === "Number" && typeof x === "bigint") return { ...constant<number>(Number(x)), exactInteger: x }
    const rounded = op === "parseFloat" ? Number.parseFloat(String(x)) : op === "parseInt" ? Number.parseInt(String(x), radix) : Number(x)
    const exactInteger = typeof x === "string" && !Number.isSafeInteger(rounded) ? exactIntegerText(x, op, radix) : undefined
    return exactInteger === undefined ? constant<number>(rounded) : { ...constant<number>(rounded), exactInteger }
  }
  if (!isKind(value, "text") || (op === "parseInt" && radix !== undefined && radix !== 10)) return undefined
  const key = `${value.id}:numeric`
  const prior = state.externals.get(key)
  if (isKind(prior, "number")) {
    return prior.term.inputs.values().next().value?.text === op ? prior.term : undefined
  }
  const term = inputTerm<number>({ id: `f${model.id()}`, name: value.name, sort: "number", text: op, textId: value.id })
  state.externals.set(key, num(term))
  return term
}

export const toText = (v: Value): string | Value => {
  if (isKind(v, "text")) return v
  if (isKind(v, "weak-missing")) return "undefined"
  if (concrete(v) && typeof v !== "symbol") return String(scalar(v))
  return unknown("The conversion to string depends on an unresolved value or coercion hook.")
}

const exactTerm = (v: Value) => (isKind(v, "integer") ? v.term : typeof v === "bigint" ? constant<bigint>(v) : undefined)

const equal = (model: Model, state: State, a: Value, b: Value, strict: boolean): Bool | undefined => {
  if (isKind(a, "unknown") || isKind(b, "unknown")) return undefined
  const left = exactTerm(a),
    right = exactTerm(b)
  if (left !== undefined && right !== undefined) return integerCompare("==", left, right)
  if (isKind(a, "number") && isKind(b, "number")) return compare("==", a.term, b.term)
  if (isKind(a, "bool") && isKind(b, "bool")) return not(xor(a.term, b.term))
  if (isKind(a, "ref") && isKind(b, "ref")) return constant<boolean>(a.id === b.id)
  if (nullish(a) || nullish(b)) {
    return constant<boolean>(nullish(a) && nullish(b) && (!strict || (a === null) === (b === null)))
  }
  if (strict && definiteType(a) !== definiteType(b)) return constant<boolean>(false)
  if (isKind(a, "text") || isKind(b, "text")) {
    if (isKind(a, "text") && isKind(b, "text")) return a.id === b.id ? constant<boolean>(true) : undefined
    const text = isKind(a, "text") ? a : isKind(b, "text") ? b : undefined
    const other = isKind(a, "text") ? b : a
    if (text !== undefined && other === "") {
      const nonempty = truth(model, state, text)
      return nonempty === undefined ? undefined : not(nonempty)
    }
    // Non-emptiness and numeric conversion of the same string are not
    // independent. An unsupported relation can never produce a witness.
    return undefined
  }
  if (concrete(a) && concrete(b)) {
    const x = scalar(a),
      y = scalar(b)
    return constant<boolean>(strict ? x === y : x == y)
  }
  if (!strict && (isKind(a, "ref") || isKind(b, "ref"))) return undefined
  return strict && typeof a === "object" && typeof b === "object" ? constant<boolean>(a === b) : undefined
}

const compareConcrete = (a: ReturnType<typeof scalar>, b: ReturnType<typeof scalar>, op: Comparison): boolean | undefined => {
  if (typeof a === "string" && typeof b === "string") {
    if (op === "<") return a < b
    if (op === "<=") return a <= b
    if (op === ">") return a > b
    return a >= b
  }
  if (typeof a === "bigint" && typeof b === "bigint") {
    if (op === "<") return a < b
    if (op === "<=") return a <= b
    if (op === ">") return a > b
    return a >= b
  }
  return undefined
}
const bigintArithmetic = (op: Arithmetic, a: bigint, b: bigint): Value => {
  if (op === "+") return a + b
  if (op === "-") return a - b
  if (op === "*") return a * b
  if (b === 0n) return { kind: "exception", value: "RangeError: BigInt division by zero" }
  if (op === "/") return a / b
  return a % b
}

export const binary = (model: Model, state: State, operator: SyntaxKind, a: Value, b: Value): Value => {
  const { ts } = model
  const k = ts.SyntaxKind
  const strict = operator === k.EqualsEqualsEqualsToken || operator === k.ExclamationEqualsEqualsToken
  const notEqual = operator === k.ExclamationEqualsToken || operator === k.ExclamationEqualsEqualsToken
  if (strict || notEqual || operator === k.EqualsEqualsToken) {
    const result = equal(model, state, a, b, strict)
    return result === undefined ? unknown("Equality depends on an unresolved value or coercion.") : bool(notEqual ? not(result) : result)
  }
  const comparisons = new Map<SyntaxKind, Comparison>([
    [k.LessThanToken, "<"],
    [k.LessThanEqualsToken, "<="],
    [k.GreaterThanToken, ">"],
    [k.GreaterThanEqualsToken, ">="],
  ])
  const comparison = comparisons.get(operator)
  if (comparison !== undefined) {
    const leftInteger = exactTerm(a),
      rightInteger = exactTerm(b)
    if (leftInteger !== undefined && rightInteger !== undefined) return bool(integerCompare(comparison, leftInteger, rightInteger))
    const known = compareConcrete(scalar(a), scalar(b), comparison)
    if (known !== undefined) return bool(known)
    if (leftInteger !== undefined || rightInteger !== undefined) return unknown("A mixed Number and BigInt comparison needs an exact cross-type relation.")
    const left = toNumber(model, state, a),
      right = toNumber(model, state, b)
    if (left !== undefined && right !== undefined) return bool(compare(comparison, left, right, true))
    return unknown("The relational operands are not modeled numeric or ordered string values.")
  }
  if (operator === k.PlusToken && (typeof a === "string" || typeof b === "string")) {
    const lhs = toText(a),
      rhs = toText(b)
    return typeof lhs === "string" && typeof rhs === "string" ? lhs + rhs : unknown("The string concatenation has unresolved code units.")
  }
  const operations = new Map<SyntaxKind, Arithmetic>([
    [k.PlusToken, "+"],
    [k.MinusToken, "-"],
    [k.AsteriskToken, "*"],
    [k.SlashToken, "/"],
    [k.PercentToken, "%"],
  ])
  const op = operations.get(operator)
  if (op !== undefined) {
    if (typeof a === "bigint" && typeof b === "bigint") return bigintArithmetic(op, a, b)
    const leftInteger = exactTerm(a),
      rightInteger = exactTerm(b)
    if (leftInteger !== undefined && rightInteger !== undefined && (op === "+" || op === "-" || op === "*"))
      return { kind: "integer", term: integerArithmetic(op, leftInteger, rightInteger) }
    if (isKind(a, "integer") || isKind(b, "integer")) return unknown("This symbolic BigInt operation needs additional integer semantics.")
    if (typeof a === "bigint" || typeof b === "bigint") return { kind: "exception", value: "TypeError: mixed Number and BigInt arithmetic" }
    if (operator === k.PlusToken && (isKind(a, "text") || isKind(b, "text"))) return unknown("String concatenation has unresolved code units.")
    const left = toNumber(model, state, a),
      right = toNumber(model, state, b)
    if (left !== undefined && right !== undefined) return num(arithmetic(op, left, right))
  }
  if (operator === k.InstanceOfKeyword) {
    if (isKind(b, "intrinsic") && isKind(a, "ref")) {
      const kind = state.heap.get(a.id)?.kind
      if (b.name === "SuppressedError") return bool(kind === "suppressed")
      if (b.name === "Error") return bool(kind === "error" || kind === "suppressed")
      if (b.name === "RegExp") return bool(kind === "regexp")
    }
  }
  return unknown(`The ${ts.SyntaxKind[operator]} operator requires unmodeled operands or coercions.`)
}

export const unaryOperator = (model: Model, state: State, operator: SyntaxKind, value: Value): Value => {
  const k = model.ts.SyntaxKind
  if (operator === k.ExclamationToken) {
    const test = truth(model, state, value)
    return test === undefined ? unknown("The operand's truth value is unavailable.") : bool(not(test))
  }
  if (operator === k.MinusToken && typeof value === "bigint") return -value
  if (operator === k.MinusToken && isKind(value, "integer")) return { kind: "integer", term: integerArithmetic("-", constant<bigint>(0n), value.term) }
  if (operator === k.MinusToken || operator === k.PlusToken) {
    if (typeof value === "bigint") return { kind: "exception", value: "TypeError: unary plus of BigInt" }
    const n = toNumber(model, state, value)
    if (n !== undefined) {
      if (operator === k.PlusToken) return num(n)
      const result = negate(n)
      return num(n.exactInteger === undefined ? result : { ...result, exactInteger: -n.exactInteger })
    }
  }
  return unknown(`Unsupported unary operator ${model.ts.SyntaxKind[operator]}.`)
}

export const runtimeType = (value: Value): Value => definiteType(value) ?? unknown("The runtime type of the unresolved value is unavailable.")
export const logicalBoth = (a: Bool, b: Bool): Bool => and(a, b)
export const staticIntrinsic = (name: string): Value => intrinsic(name)
