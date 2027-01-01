import type { Expression, JsxOpeningLikeElement, Node, PropertyName } from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import { assign, makeClosure } from "./bindings"
import {
  checked,
  equal,
  FocusUnsupported,
  is,
  isArray,
  record,
  scalar,
  truth,
  unknown,
  type ElementValue,
  type Environment,
  type Runtime,
  type Scalar,
  type Value,
} from "./runtime"

const SHORT = Symbol("optional chain stopped")
type ChainValue = Value | typeof SHORT
const unwrapShort = (value: ChainValue): Value => (value === SHORT ? undefined : value)

const nameOf = (rt: Runtime, name: PropertyName, env: Environment): string => {
  const { ts } = rt.program
  if (ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name)) return name.text
  if (ts.isComputedPropertyName(name)) return String(scalar(rt.evaluate(name.expression, env), name))
  throw new FocusUnsupported(name, "Cannot determine this property name.")
}

const jsxTag = (rt: Runtime, tag: JsxOpeningLikeElement["tagName"], env: Environment): Value => {
  const { ts } = rt.program
  if (ts.isIdentifier(tag) && /^[a-z]/.test(tag.text)) return tag.text
  if (ts.isIdentifier(tag)) return rt.moduleBinding(tag, env)
  if (ts.isPropertyAccessExpression(tag)) return rt.member(jsxTagReference(rt, tag.expression, env), tag.name.text, tag)
  throw new FocusUnsupported(tag, "Unsupported JSX namespace in a dialog flow.")
}

const jsxTagReference = (rt: Runtime, tag: Expression, env: Environment): Value => {
  const { ts } = rt.program
  return ts.isIdentifier(tag) ? rt.moduleBinding(tag, env) : rt.evaluate(tag, env)
}

const jsx = (rt: Runtime, at: JsxOpeningLikeElement, children: readonly Node[], env: Environment): ElementValue => {
  const { ts } = rt.program
  const tag = jsxTag(rt, at.tagName, env)
  const attrs = new Map<string, Value>()
  for (const prop of at.attributes.properties) {
    if (ts.isJsxSpreadAttribute(prop)) {
      const value = rt.evaluate(prop.expression, env)
      if (value == null) continue
      if (!is(value, "record")) throw new FocusUnsupported(prop, "A JSX spread may change the dialog or its controls.")
      for (const [key, field] of value.fields) attrs.set(key, field)
    } else {
      if (!ts.isIdentifier(prop.name)) throw new FocusUnsupported(prop.name, "Cannot determine a namespaced JSX attribute.")
      const init = prop.initializer
      const value = !init ? true : ts.isStringLiteral(init) ? init.text : ts.isJsxExpression(init) ? init.expression && rt.evaluate(init.expression, env) : rt.evaluate(init, env)
      attrs.set(prop.name.text, value)
    }
  }
  const body = children.map((child) => jsxChild(rt, child, env))
  if (children.length > 0) attrs.set("children", body.length === 1 ? body[0] : body)
  return { kind: "element", tag, attrs, children: children.length > 0 ? body : attrs.has("children") ? [attrs.get("children")] : [], at }
}

const jsxChild = (rt: Runtime, child: Node, env: Environment): Value => {
  const { ts } = rt.program
  if (ts.isJsxText(child)) return child.text
  if (ts.isJsxExpression(child)) return child.expression && rt.evaluate(child.expression, env)
  if (ts.isJsxElement(child) || ts.isJsxFragment(child) || ts.isJsxSelfClosingElement(child)) return rt.evaluate(child, env)
  throw new FocusUnsupported(child, "Cannot determine this JSX child.")
}

const loosePrimitiveEquality = (left: Scalar, right: Scalar): boolean => {
  if (left === right) return true
  if (left == null || right == null) return left == null && right == null
  if (typeof left === typeof right) return false
  return Number(left) === Number(right)
}

const binary = (rt: Runtime, expr: import("typescript").BinaryExpression, env: Environment): Value => {
  const { ts } = rt.program
  const op = expr.operatorToken.kind
  const K = ts.SyntaxKind
  if (op === K.EqualsToken) return assign(rt, expr.left, rt.evaluate(expr.right, env), env)
  const lhs = rt.evaluate(expr.left, env)
  if (op === K.AmpersandAmpersandToken) return truth(lhs, expr.left) ? rt.evaluate(expr.right, env) : lhs
  if (op === K.BarBarToken) return truth(lhs, expr.left) ? lhs : rt.evaluate(expr.right, env)
  if (op === K.QuestionQuestionToken) return checked(lhs, expr.left) == null ? rt.evaluate(expr.right, env) : lhs
  const rhs = rt.evaluate(expr.right, env)
  if (op === K.CommaToken) return rhs
  if (op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken) return equal(lhs, rhs, expr) === (op === K.EqualsEqualsEqualsToken)
  const left = scalar(lhs, expr.left)
  const right = scalar(rhs, expr.right)
  switch (op) {
    case K.EqualsEqualsToken:
      return loosePrimitiveEquality(left, right)
    case K.ExclamationEqualsToken:
      return !loosePrimitiveEquality(left, right)
    case K.PlusToken:
      return typeof left === "string" || typeof right === "string" ? String(left) + String(right) : Number(left) + Number(right)
    case K.MinusToken:
      return Number(left) - Number(right)
    case K.AsteriskToken:
      return Number(left) * Number(right)
    case K.SlashToken:
      return Number(left) / Number(right)
    case K.PercentToken:
      return Number(left) % Number(right)
    case K.LessThanToken:
      return typeof left === "string" && typeof right === "string" ? left < right : Number(left) < Number(right)
    case K.LessThanEqualsToken:
      return typeof left === "string" && typeof right === "string" ? left <= right : Number(left) <= Number(right)
    case K.GreaterThanToken:
      return typeof left === "string" && typeof right === "string" ? left > right : Number(left) > Number(right)
    case K.GreaterThanEqualsToken:
      return typeof left === "string" && typeof right === "string" ? left >= right : Number(left) >= Number(right)
    default:
      throw new FocusUnsupported(expr, `Cannot execute the '${expr.operatorToken.getText()}' operation on a focus path.`)
  }
}

const argumentValues = (rt: Runtime, args: readonly Expression[], env: Environment): Value[] => {
  const { ts } = rt.program
  const values: Value[] = []
  for (const arg of args) {
    if (ts.isOmittedExpression(arg)) values.push(undefined)
    else if (ts.isSpreadElement(arg)) {
      const value = rt.evaluate(arg.expression, env)
      if (!isArray(value)) throw new FocusUnsupported(arg, "Cannot determine spread arguments on a focus path.")
      values.push(...value)
    } else values.push(rt.evaluate(arg, env))
  }
  return values
}

const chain = (rt: Runtime, expr: Expression, env: Environment): ChainValue => {
  const { ts } = rt.program
  if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
    const receiver = chain(rt, expr.expression, env)
    if (receiver === SHORT || (expr.questionDotToken && receiver == null)) return SHORT
    const key = ts.isPropertyAccessExpression(expr) ? expr.name.text : String(scalar(rt.evaluate(expr.argumentExpression, env), expr))
    return rt.member(receiver, key, expr)
  }
  if (ts.isCallExpression(expr)) {
    const fn = chain(rt, expr.expression, env)
    if (fn === SHORT || (expr.questionDotToken && fn == null)) return SHORT
    const callee = unwrapExpr(ts, expr.expression)
    const method = ts.isPropertyAccessExpression(callee) || ts.isElementAccessExpression(callee)
    return rt.call(fn, argumentValues(rt, expr.arguments, env), expr, env.instance, method)
  }
  return evaluateValue(rt, expr, env)
}

export const evaluateValue = (rt: Runtime, expr: Expression, env: Environment): Value => {
  rt.budget.tick()
  const { ts } = rt.program
  const atom = unwrapExpr(ts, expr)
  const K = ts.SyntaxKind
  if (ts.isIdentifier(atom)) return rt.moduleBinding(atom, env)
  if (atom.kind === K.TrueKeyword) return true
  if (atom.kind === K.FalseKeyword) return false
  if (atom.kind === K.NullKeyword) return null
  if (ts.isStringLiteral(atom) || ts.isNoSubstitutionTemplateLiteral(atom)) return atom.text
  if (ts.isNumericLiteral(atom)) return Number(atom.text)
  if (ts.isArrowFunction(atom) || ts.isFunctionExpression(atom)) return makeClosure(atom, env)
  if (ts.isConditionalExpression(atom)) return rt.evaluate(truth(rt.evaluate(atom.condition, env), atom.condition) ? atom.whenTrue : atom.whenFalse, env)
  if (ts.isBinaryExpression(atom)) return binary(rt, atom, env)
  if (ts.isPrefixUnaryExpression(atom)) {
    const value = rt.evaluate(atom.operand, env)
    if (atom.operator === K.ExclamationToken) return !truth(value, atom.operand)
    if (atom.operator === K.PlusToken || atom.operator === K.MinusToken) {
      const n = Number(scalar(value, atom.operand))
      return atom.operator === K.MinusToken ? -n : n
    }
  }
  if (ts.isVoidExpression(atom)) {
    rt.evaluate(atom.expression, env)
    return undefined
  }
  if (ts.isTypeOfExpression(atom)) {
    const value = checked(rt.evaluate(atom.expression, env), atom)
    return is(value, "closure") || is(value, "call") ? "function" : typeof value
  }
  if (ts.isPropertyAccessExpression(atom) || ts.isElementAccessExpression(atom) || ts.isCallExpression(atom)) return unwrapShort(chain(rt, atom, env))
  if (ts.isJsxElement(atom)) return jsx(rt, atom.openingElement, atom.children, env)
  if (ts.isJsxSelfClosingElement(atom)) return jsx(rt, atom, [], env)
  if (ts.isJsxFragment(atom)) return atom.children.map((child) => jsxChild(rt, child, env))
  if (ts.isArrayLiteralExpression(atom)) return argumentValues(rt, atom.elements, env)
  if (ts.isObjectLiteralExpression(atom)) {
    const fields = new Map<string, Value>()
    for (const prop of atom.properties) {
      if (ts.isPropertyAssignment(prop)) fields.set(nameOf(rt, prop.name, env), rt.evaluate(prop.initializer, env))
      else if (ts.isShorthandPropertyAssignment(prop)) fields.set(prop.name.text, rt.moduleBinding(prop.name, env))
      else if (ts.isMethodDeclaration(prop)) fields.set(nameOf(rt, prop.name, env), makeClosure(prop, env))
      else if (ts.isSpreadAssignment(prop)) {
        const value = rt.evaluate(prop.expression, env)
        if (value == null) continue
        if (!is(value, "record")) throw new FocusUnsupported(prop, "Cannot determine properties from an object spread on a focus path.")
        for (const [key, field] of value.fields) fields.set(key, field)
      } else throw new FocusUnsupported(prop, "Cannot execute an accessor in a focus model.")
    }
    return record(fields)
  }
  if (ts.isTemplateExpression(atom)) return atom.head.text + atom.templateSpans.map((span) => String(scalar(rt.evaluate(span.expression, env), span)) + span.literal.text).join("")
  if (ts.isAwaitExpression(atom)) throw new FocusUnsupported(atom, "A focus transition awaits an asynchronous result.")
  throw new FocusUnsupported(atom, `Cannot evaluate ${K[atom.kind]} on a focus path.`)
}

export const intIndex = (index: Scalar, length: number): number => {
  const i = Math.trunc(Number(index) || 0)
  return i < 0 ? length + i : i
}

export const missingMember = (key: string): Value => unknown(`The value of property '${key}' is unavailable for focus analysis.`)
