import type { BinaryExpression, PostfixUnaryExpression, PrefixUnaryExpression } from "../../../lang/ts"
import type { CssSite } from "../../../extract/css/syntax"
import { DomNode, Unsupported } from "./model"
import { Collection, JsError, Native, UnknownValue, expectPrimitive, isPrimitive, truth, type Primitive, type Scope, type Value } from "./values"
import type { DomVm, Eval } from "./vm"

const equalLoose = (a: Value, b: Value, site: CssSite): boolean => {
  if (a === b || (a == null && b == null)) return true
  if (a == null || b == null) return false
  if (typeof a === typeof b) return false
  if (!isPrimitive(a) || !isPrimitive(b)) throw new Unsupported(site, "Coercive equality could invoke an application conversion hook.")
  if (typeof a === "boolean") return equalLoose(Number(a), b, site)
  if (typeof b === "boolean") return equalLoose(a, Number(b), site)
  if (typeof a === "number" && typeof b === "string") return a === Number(b)
  if (typeof b === "number" && typeof a === "string") return Number(a) === b
  if (typeof a === "bigint" || typeof b === "bigint") throw new Unsupported(site, "Mixed bigint equality requires additional coercion semantics.")
  return false
}

const instance = (value: Value, constructor: Value, site: CssSite): boolean => {
  if (!(constructor instanceof Native)) throw new Unsupported(site, "The instanceof prototype chain is unresolved.")
  if (constructor.op === "Node") return value instanceof DomNode
  if (constructor.op === "HTMLElement" || constructor.op === "Element") return value instanceof DomNode && value.kind === "element"
  if (constructor.op === "HTMLDialogElement") return value instanceof DomNode && value.tag === "dialog"
  if (constructor.op === "ShadowRoot") return value instanceof DomNode && value.kind === "shadow"
  if (constructor.op === "HTMLCollection") return value instanceof Collection && value.live
  if (constructor.op === "NodeList") return value instanceof Collection && !value.live
  if (constructor.op === "Array") return Array.isArray(value)
  throw new Unsupported(site, `The instanceof check for '${constructor.op}' is outside the DOM model.`)
}

const numeric = (left: Primitive, right: Primitive, operator: string, site: CssSite): Value => {
  if (operator === "+" && (typeof left === "string" || typeof right === "string")) return String(left) + String(right)
  if (typeof left === "bigint" || typeof right === "bigint") {
    if (typeof left !== "bigint" || typeof right !== "bigint") throw new JsError("TypeError: cannot mix bigint and number.")
    if ((operator === "/" || operator === "%") && right === 0n) throw new JsError("RangeError: division by zero.")
    switch (operator) {
      case "+":
        return left + right
      case "-":
        return left - right
      case "*":
        return left * right
      case "/":
        return left / right
      case "%":
        return left % right
      default:
        throw new Unsupported(site, `Bigint operator '${operator}' is outside the DOM model.`)
    }
  }
  const a = Number(left)
  const b = Number(right)
  switch (operator) {
    case "+":
      return a + b
    case "-":
      return a - b
    case "*":
      return a * b
    case "/":
      return a / b
    case "%":
      return a % b
    case "**":
      return a ** b
    case "&":
      return a & b
    case "|":
      return a | b
    case "^":
      return a ^ b
    case "<<":
      return a << b
    case ">>":
      return a >> b
    case ">>>":
      return a >>> b
    default:
      throw new Unsupported(site, `Operator '${operator}' is outside the DOM model.`)
  }
}

export const binary = async function* (vm: DomVm, e: BinaryExpression, scope: Scope): Eval {
  const site = vm.site(e)
  const op = e.operatorToken.getText()
  if (["=", "+=", "-=", "*=", "/=", "%=", "||=", "&&=", "??="].includes(op)) {
    const ref = yield* vm.reference(e.left, scope)
    const old = op === "=" ? undefined : ref.get()
    if ((op === "||=" && truth(old, site)) || (op === "&&=" && !truth(old, site)) || (op === "??=" && old != null)) return old
    const value = yield* vm.evaluate(e.right, scope)
    const result = ["=", "||=", "&&=", "??="].includes(op) ? value : numeric(expectPrimitive(old, site), expectPrimitive(value, site), op.slice(0, -1), site)
    ref.set(result)
    return result
  }
  const left = yield* vm.evaluate(e.left, scope)
  if (op === "&&") return truth(left, site) ? yield* vm.evaluate(e.right, scope) : left
  if (op === "||") return truth(left, site) ? left : yield* vm.evaluate(e.right, scope)
  if (op === "??") return left == null ? yield* vm.evaluate(e.right, scope) : left
  const right = yield* vm.evaluate(e.right, scope)
  if (op === ",") return right
  if (left instanceof UnknownValue) return left
  if (right instanceof UnknownValue) return right
  if (["===", "!==", "==", "!="].includes(op)) {
    const same = (op.length === 3 ? left === right : equalLoose(left, right, site)) || vm.events.referenceEquality(left, right)
    if (left !== right) {
      vm.events.boundary("identity", left, right, same)
      vm.events.boundary("identity", right, left, same)
    }
    return op === "===" || op === "==" ? same : !same
  }
  if (op === "instanceof") return instance(left, right, site)
  const a = expectPrimitive(left, site)
  const b = expectPrimitive(right, site)
  if (["<", ">", "<=", ">="].includes(op)) {
    if (typeof a === "bigint" || typeof b === "bigint") throw new Unsupported(site, "Mixed bigint relational coercion is outside this DOM model.")
    const first = typeof a === "string" && typeof b === "string" ? a : Number(a)
    const second = typeof a === "string" && typeof b === "string" ? b : Number(b)
    const result = op === "<" ? first < second : op === ">" ? first > second : op === "<=" ? first <= second : first >= second
    if (typeof first === "number" && typeof second === "number") {
      if (op === "<") vm.live.compare(e.right, "<", first, second, result)
      if (op === ">") vm.live.compare(e.left, "<", second, first, result)
      if (op === "<=") vm.live.compare(e.right, "<=", first, second, result)
      if (op === ">=") vm.live.compare(e.left, "<=", second, first, result)
    }
    return result
  }
  const result = numeric(a, b, op, site)
  if (typeof a === "number" && typeof b === "number" && typeof result === "number" && Number.isSafeInteger(result)) {
    if (op === "+" || op === "-") vm.live.offset(e, e.left, op === "+" ? b : -b)
    if (op === "+") vm.live.offset(e, e.right, a)
  }
  return result
}

export const unary = async function* (vm: DomVm, e: PrefixUnaryExpression | PostfixUnaryExpression, scope: Scope): Eval {
  const { ts } = vm
  const site = vm.site(e)
  const K = ts.SyntaxKind
  if (e.operator === K.PlusPlusToken || e.operator === K.MinusMinusToken) {
    const reference = yield* vm.reference(e.operand, scope)
    const raw = expectPrimitive(reference.get(), site)
    const value = typeof raw === "bigint" ? raw : Number(raw)
    const result = typeof value === "bigint" ? value + (e.operator === K.PlusPlusToken ? 1n : -1n) : value + (e.operator === K.PlusPlusToken ? 1 : -1)
    reference.set(result)
    return ts.isPrefixUnaryExpression(e) ? result : value
  }
  const value = yield* vm.evaluate(e.operand, scope)
  if (e.operator === K.ExclamationToken) return !truth(value, site)
  const raw = expectPrimitive(value, site)
  if (e.operator === K.PlusToken) {
    if (typeof raw === "bigint") throw new JsError("TypeError: conversion of bigint to number.")
    return Number(raw)
  }
  if (e.operator === K.MinusToken) return typeof raw === "bigint" ? -raw : -Number(raw)
  if (e.operator === K.TildeToken) return typeof raw === "bigint" ? ~raw : ~Number(raw)
  throw new Unsupported(site, "Unary operator is outside the DOM model.")
}
