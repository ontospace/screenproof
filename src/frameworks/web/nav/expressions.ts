import type { BinaryExpression, Expression, Node } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import { Boundary } from "./model"
import { jsx } from "./jsx"
import { propertyKey, type Frame, type VM } from "./vm"
import { Closure, ProjectedInput, RecordValue, URLPart, asPrimitive, type Evaluation, type Primitive, type Value } from "./values"

interface Access {
  readonly target: Value
  readonly key: string
  readonly short: boolean
}

type Member = import("../../../lang/ts").PropertyAccessExpression | import("../../../lang/ts").ElementAccessExpression

const member = async function* (vm: VM, node: Member, frame: Frame): Evaluation<Access> {
  const ts = vm.ts
  const nested = node.expression
  let target: Value
  if (ts.isPropertyAccessExpression(nested) || ts.isElementAccessExpression(nested)) {
    const prior = yield* member(vm, nested, frame)
    if (prior.short) return prior
    target = await vm.read(prior.target, prior.key, nested)
  } else {
    target = yield* vm.eval(nested, frame)
    if (ts.isOptionalChain(nested) && vm.shortChain.has(nested)) return { target: undefined, key: "", short: true }
  }
  if (node.questionDotToken && (target === undefined || target === null)) return { target, key: "", short: true }
  const key = ts.isPropertyAccessExpression(node) ? node.name.text : propertyKey(yield* vm.eval(node.argumentExpression, frame), node)
  return { target, key, short: false }
}

interface Reference {
  readonly read: () => Promise<Value>
  readonly write: (value: Value) => Promise<unknown>
}

const reference = async function* (vm: VM, node: Expression, frame: Frame): Evaluation<Reference> {
  const ts = vm.ts
  const expr = unwrapExpr(ts, node)
  if (ts.isIdentifier(expr)) return { read: async () => await vm.lookup(expr, frame), write: async (value) => await vm.assign(expr, frame, value) }
  if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
    const target = yield* member(vm, expr, frame)
    if (target.short) throw new Boundary("An optional chain cannot be assigned.", node)
    return { read: async () => await vm.read(target.target, target.key, expr), write: async (value) => await vm.write(target.target, target.key, value, expr) }
  }
  throw new Boundary("The expression is not a supported assignment target.", node)
}

const argumentsOf = async function* (vm: VM, nodes: readonly Expression[], frame: Frame): Evaluation<Value[]> {
  const result: Value[] = []
  for (const node of nodes) {
    if (vm.ts.isOmittedExpression(node)) result.length += 1
    else if (vm.ts.isSpreadElement(node)) {
      const value = yield* vm.eval(node.expression, frame)
      if (!Array.isArray(value) && typeof value !== "string") throw new Boundary("Spread needs a modeled iterator.", node)
      result.push(...value)
    } else result.push(yield* vm.eval(node, frame))
  }
  return result
}

const maths = (op: string, l: Primitive, r: Primitive, node: Node): Value => {
  if (op === "+" && (typeof l === "string" || typeof r === "string")) return String(l) + String(r)
  if (typeof l === "bigint" || typeof r === "bigint") {
    if (typeof l !== "bigint" || typeof r !== "bigint") throw new Boundary("Mixed BigInt and number arithmetic is outside this projection.", node)
    switch (op) {
      case "+":
        return l + r
      case "-":
        return l - r
      case "*":
        return l * r
      case "/":
      case "%":
        if (r === 0n) throw new Boundary("A BigInt divide-by-zero exception needs a modeled error object.", node)
        return op === "/" ? l / r : l % r
      default:
        throw new Boundary(`BigInt operator '${op}' is outside this projection.`, node)
    }
  }
  const a = Number(l)
  const b = Number(r)
  switch (op) {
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
    default:
      throw new Boundary(`The numeric operator '${op}' is not modeled.`, node)
  }
}

const compare = (op: string, l: Primitive, r: Primitive, node: Node): boolean => {
  const left = typeof l === "string" && typeof r === "string" ? l : typeof l === "bigint" ? l : Number(l)
  const right = typeof l === "string" && typeof r === "string" ? r : typeof r === "bigint" ? r : Number(r)
  if ((typeof l === "string" && typeof r === "bigint") || (typeof l === "bigint" && typeof r === "string"))
    throw new Boundary("String and BigInt comparison needs exact parsing.", node)
  switch (op) {
    case "<":
      return left < right
    case "<=":
      return left <= right
    case ">":
      return left > right
    case ">=":
      return left >= right
    default:
      throw new Boundary("Unsupported comparison.", node)
  }
}

const assignmentOps = new Set(["=", "+=", "-=", "*=", "/=", "%=", "**=", "&&=", "||=", "??="])
const numericOps = new Set(["+", "-", "*", "/", "%", "**"])
const comparisonOps = new Set(["<", "<=", ">", ">="])

const binary = async function* (vm: VM, node: BinaryExpression, frame: Frame): Evaluation {
  const op = node.operatorToken.getText()
  if (assignmentOps.has(op)) {
    const ref = yield* reference(vm, node.left, frame)
    const left = op === "=" ? undefined : await ref.read()
    if ((op === "&&=" && !vm.truth(left, node)) || (op === "||=" && vm.truth(left, node)) || (op === "??=" && left !== null && left !== undefined)) return left
    const right = yield* vm.eval(node.right, frame)
    const value = op === "=" || op === "&&=" || op === "||=" || op === "??=" ? right : maths(op.slice(0, -1), asPrimitive(left, node), asPrimitive(right, node), node)
    await ref.write(value)
    return value
  }
  const left = yield* vm.eval(node.left, frame)
  if ((op === "&&" && !vm.truth(left, node)) || (op === "||" && vm.truth(left, node)) || (op === "??" && left !== undefined && left !== null)) return left
  const right = yield* vm.eval(node.right, frame)
  if (op === "&&" || op === "||" || op === "??" || op === ",") return right
  if (op === "===" || op === "!==") return vm.equal(left, right, node) === (op === "===")
  if (op === "==" || op === "!=") {
    if (left == null || right == null) return (left == null && right == null) === (op === "==")
    if (typeof left !== typeof right) throw new Boundary("Coercive equality between unlike values is not lowered.", node)
    return vm.equal(left, right, node) === (op === "==")
  }
  if (numericOps.has(op)) return maths(op, asPrimitive(left, node), asPrimitive(right, node), node)
  if (comparisonOps.has(op)) return compare(op, asPrimitive(left, node), asPrimitive(right, node), node)
  if (op === "instanceof") return vm.host.instanceOf(left, right, node)
  if (op === "in" && right instanceof RecordValue) return right.fields.has(propertyKey(left, node))
  throw new Boundary(`Binary operator '${op}' is outside the browser projection.`, node)
}

const object = async function* (vm: VM, node: import("../../../lang/ts").ObjectLiteralExpression, frame: Frame): Evaluation<RecordValue> {
  const ts = vm.ts
  const result = new RecordValue()
  for (const attr of node.properties) {
    if (ts.isSpreadAssignment(attr)) {
      const value = yield* vm.eval(attr.expression, frame)
      if (!(value instanceof RecordValue) || value.type !== "Object") throw new Boundary("The object spread has an unresolved property set.", attr)
      for (const [key, item] of value.fields) result.fields.set(key, item)
      continue
    }
    const name = attr.name
    if (name === undefined) throw new Boundary("The object member has no representable key.", attr)
    const key = ts.isComputedPropertyName(name)
      ? propertyKey(yield* vm.eval(name.expression, frame), name)
      : ts.isIdentifier(name) || ts.isStringLiteralLike(name) || ts.isNumericLiteral(name)
        ? name.text
        : undefined
    if (key === undefined || key === "__proto__") throw new Boundary("The object literal changes its prototype or uses an unsupported key.", attr)
    if (ts.isPropertyAssignment(attr)) result.fields.set(key, yield* vm.eval(attr.initializer, frame))
    else if (ts.isShorthandPropertyAssignment(attr)) {
      const symbol = await vm.program.checker.getShorthandAssignmentValueSymbol(attr)
      const definition = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
      const definitionName = definition && "name" in definition ? (definition.name as Node) : attr.name
      result.fields.set(key, await vm.lookup(ts.isIdentifier(definitionName) ? definitionName : attr.name, frame))
    } else if (ts.isMethodDeclaration(attr)) result.fields.set(key, new Closure(attr, frame.scope, frame.receiver))
    else throw new Boundary("Object accessor effects are not lowered.", attr)
  }
  return result
}

const calls = async function* (vm: VM, expr: import("../../../lang/ts").CallExpression | import("../../../lang/ts").NewExpression, frame: Frame): Evaluation {
  const ts = vm.ts
  const target = expr.expression
  let receiver: Value
  let callable: Value
  if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
    const access = yield* member(vm, target, frame)
    if (access.short) {
      vm.shortChain.add(expr)
      return undefined
    }
    receiver = access.target
    callable = await vm.read(receiver, access.key, target)
  } else callable = yield* vm.eval(target, frame)
  if ((ts.isOptionalChain(target) && vm.shortChain.has(target)) || (ts.isCallExpression(expr) && expr.questionDotToken && (callable === null || callable === undefined))) {
    vm.shortChain.add(expr)
    return undefined
  }
  const args = yield* argumentsOf(vm, expr.arguments ?? [], frame)
  return await vm.invoke(callable, args, expr, receiver)
}

export const evaluate = async function* (vm: VM, node: Expression, frame: Frame): Evaluation {
  const ts = vm.ts
  await vm.step(node)
  const expr = unwrapExpr(ts, node)
  const K = ts.SyntaxKind
  vm.shortChain.delete(expr)
  if (expr.kind === K.TrueKeyword || expr.kind === K.FalseKeyword) return expr.kind === K.TrueKeyword
  if (expr.kind === K.NullKeyword) return null
  if (expr.kind === K.ThisKeyword) return frame.receiver
  if (ts.isStringLiteralLike(expr)) return expr.text
  if (ts.isNumericLiteral(expr)) return Number(expr.text)
  if (ts.isBigIntLiteral(expr)) return BigInt(expr.text.slice(0, -1))
  if (ts.isIdentifier(expr)) return await vm.lookup(expr, frame)
  if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) return new Closure(expr, frame.scope, frame.receiver)
  if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
    const access = yield* member(vm, expr, frame)
    if (access.short) {
      vm.shortChain.add(expr)
      return undefined
    }
    return await vm.read(access.target, access.key, expr)
  }
  if (ts.isCallExpression(expr) || ts.isNewExpression(expr)) return yield* calls(vm, expr, frame)
  if (ts.isArrayLiteralExpression(expr)) return yield* argumentsOf(vm, expr.elements, frame)
  if (ts.isObjectLiteralExpression(expr)) return yield* object(vm, expr, frame)
  if (ts.isTemplateExpression(expr)) {
    let text = expr.head.text
    for (const span of expr.templateSpans) text += String(asPrimitive(yield* vm.eval(span.expression, frame), span)) + span.literal.text
    return text
  }
  if (ts.isConditionalExpression(expr)) return yield* vm.eval(vm.truth(yield* vm.eval(expr.condition, frame), expr) ? expr.whenTrue : expr.whenFalse, frame)
  if (ts.isBinaryExpression(expr)) return yield* binary(vm, expr, frame)
  if (ts.isAwaitExpression(expr)) {
    const value = yield* vm.eval(expr.expression, frame)
    return yield { promise: vm.schedule.fulfilled(value), node: expr }
  }
  if (ts.isVoidExpression(expr)) {
    yield* vm.eval(expr.expression, frame)
    return undefined
  }
  if (ts.isTypeOfExpression(expr)) {
    const value = yield* vm.eval(expr.expression, frame)
    if (value instanceof ProjectedInput || value instanceof URLPart) return "string"
    return value instanceof Closure || (value !== null && typeof value === "object" && "call" in value) ? "function" : typeof value
  }
  if (ts.isPostfixUnaryExpression(expr) || ts.isPrefixUnaryExpression(expr)) {
    if (expr.operator === K.PlusPlusToken || expr.operator === K.MinusMinusToken) {
      const ref = yield* reference(vm, expr.operand, frame)
      const previous = asPrimitive(await ref.read(), expr)
      const delta = expr.operator === K.PlusPlusToken ? 1 : -1
      const value = typeof previous === "bigint" ? previous + BigInt(delta) : Number(previous) + delta
      await ref.write(value)
      return ts.isPostfixUnaryExpression(expr) ? (typeof previous === "bigint" ? previous : Number(previous)) : value
    }
    if (ts.isPrefixUnaryExpression(expr)) {
      const operand = yield* vm.eval(expr.operand, frame)
      if (expr.operator === K.ExclamationToken) return !vm.truth(operand, expr)
      const primitive = asPrimitive(operand, expr)
      if (expr.operator === K.MinusToken) return typeof primitive === "bigint" ? -primitive : -Number(primitive)
      if (expr.operator === K.PlusToken && typeof primitive !== "bigint") return Number(primitive)
      if (expr.operator === K.TildeToken) return typeof primitive === "bigint" ? ~primitive : ~Number(primitive)
    }
  }
  if (ts.isJsxElement(expr) || ts.isJsxSelfClosingElement(expr) || ts.isJsxFragment(expr)) return yield* jsx(vm, expr, frame)
  throw new Boundary(`Expression '${ts.SyntaxKind[expr.kind]}' has no browser source lowering.`, expr)
}
