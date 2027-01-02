import type { CallExpression, Expression, Node, ObjectLiteralExpression, SyntaxKind } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import { RuntimeThrow, Uninitialized, callable, isRef, isText, unbox, type Code, type Environment, type Primitive, type TextPart, type Value } from "./model"
import { asPromise } from "./scheduler"
import type { Vm } from "./vm"

const primitive = (vm: Vm, value: Value, node: Node): Primitive => {
  const raw = unbox(value)
  return raw === null || typeof raw !== "object" ? raw : vm.runtime.unsupported(node, "Object-to-primitive coercion is not modeled for this operand.")
}

const parts = (value: Value, primitiveValue: Primitive): readonly TextPart[] => (isText(value) ? value.parts : [{ text: String(primitiveValue), argument: false }])

const mixedNumeric = (vm: Vm, left: number | bigint, right: number | bigint): never => {
  throw new RuntimeThrow(vm.runtime.error("Cannot mix BigInt and other types: " + typeof left + " and " + typeof right))
}

export const binary = (vm: Vm, op: SyntaxKind, a: Value, b: Value, node: Node): Value => {
  const r = vm.runtime
  const k = r.ts.SyntaxKind
  if (op === k.EqualsEqualsEqualsToken || op === k.ExclamationEqualsEqualsToken) return vm.equal(a, b) === (op === k.EqualsEqualsEqualsToken)
  if (op === k.EqualsEqualsToken || op === k.ExclamationEqualsToken) {
    if (a === null || a === undefined || b === null || b === undefined) return ((a === null || a === undefined) && (b === null || b === undefined)) === (op === k.EqualsEqualsToken)
    const left = primitive(vm, a, node)
    const right = primitive(vm, b, node)
    if (typeof left === typeof right) return vm.equal(a, b) === (op === k.EqualsEqualsToken)
    return r.unsupported(node, "This coercive equality needs ECMAScript number/string conversion.")
  }
  const x = primitive(vm, a, node)
  const y = primitive(vm, b, node)
  const open = (isText(a) && a.open) || (isText(b) && b.open)
  if (op === k.PlusToken && (typeof x === "string" || typeof y === "string")) return { kind: "text", open, parts: [...parts(a, x), ...parts(b, y)] }
  if (open) r.issue(node, "The numeric or relational operator uses a sampled string conversion.")
  if (op === k.LessThanToken && x !== undefined && y !== undefined && x !== null && y !== null) return x < y
  if (op === k.GreaterThanToken && x !== undefined && y !== undefined && x !== null && y !== null) return x > y
  if (op === k.LessThanEqualsToken && x !== undefined && y !== undefined && x !== null && y !== null) return x <= y
  if (op === k.GreaterThanEqualsToken && x !== undefined && y !== undefined && x !== null && y !== null) return x >= y
  const left = typeof x === "bigint" ? x : Number(x)
  const right = typeof y === "bigint" ? y : Number(y)
  if (typeof left === "bigint" && typeof right === "bigint") {
    switch (op) {
      case k.PlusToken:
        return left + right
      case k.MinusToken:
        return left - right
      case k.AsteriskToken:
        return left * right
      case k.SlashToken:
        if (right === 0n) throw new RuntimeThrow(r.error("Division by zero"))
        return left / right
      case k.PercentToken:
        if (right === 0n) throw new RuntimeThrow(r.error("Division by zero"))
        return left % right
      default:
        return r.unsupported(node, "The BigInt operator is outside the Node host expression model.")
    }
  }
  if (typeof left === "bigint" || typeof right === "bigint") return mixedNumeric(vm, left, right)
  switch (op) {
    case k.PlusToken:
      return left + right
    case k.MinusToken:
      return left - right
    case k.AsteriskToken:
      return left * right
    case k.SlashToken:
      return left / right
    case k.PercentToken:
      return left % right
    case k.AsteriskAsteriskToken:
      return left ** right
    case k.AmpersandToken:
      return left & right
    case k.BarToken:
      return left | right
    case k.CaretToken:
      return left ^ right
    case k.LessThanLessThanToken:
      return left << right
    case k.GreaterThanGreaterThanToken:
      return left >> right
    case k.GreaterThanGreaterThanGreaterThanToken:
      return left >>> right
    default:
      return r.unsupported(node, "The binary operator " + k[op] + " is outside the Node host expression model.")
  }
}

interface Reference {
  readonly receiver: Value
  readonly value: Value
  readonly skipped: boolean
  readonly put: (next: Value) => void
}

const noPut = (): void => undefined

const reference = async function* (vm: Vm, raw: Expression, env: Environment, read = true): Code<Reference> {
  const r = vm.runtime
  const ts = r.ts
  const node = unwrapExpr(ts, raw)
  if (ts.isIdentifier(node)) {
    const key = await r.sourceBinding(node)
    const cell = env.find(key)
    const global = cell === undefined ? await vm.global(node.text, node) : { found: false, value: undefined }
    if (cell === undefined && !global.found) return r.unsupported(node, "The identifier " + node.text + " has no resolved runtime binding.")
    if (read && cell?.value === Uninitialized) throw new RuntimeThrow(r.error(node.text + " is not initialized"))
    return {
      receiver: undefined,
      skipped: false,
      value: read ? (cell === undefined ? global.value : cell.value === Uninitialized ? undefined : cell.value) : undefined,
      put: (next) => {
        if (cell === undefined) return r.unsupported(node, "Writing a Node global is outside this model.")
        if (cell.value === Uninitialized) throw new RuntimeThrow(r.error(node.text + " is not initialized"))
        if (!env.canAssign(key)) throw new RuntimeThrow(r.error("Assignment to constant variable"))
        cell.value = next
      },
    }
  }
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    const receiver =
      ts.isPropertyAccessChain(node.expression) || ts.isElementAccessChain(node.expression)
        ? yield* reference(vm, node.expression, env)
        : { value: yield* vm.expr(node.expression, env), skipped: false }
    if ((node.questionDotToken !== undefined && receiver.value == null) || (receiver.skipped && (node.flags & ts.NodeFlags.OptionalChain) !== 0))
      return { receiver: undefined, value: undefined, skipped: true, put: noPut }
    if (receiver.value === undefined || receiver.value === null) throw new RuntimeThrow(r.error("Cannot access a property of a nullish value"))
    const name = ts.isPropertyAccessExpression(node) ? node.name.text : vm.toKey(yield* vm.expr(node.argumentExpression, env), node)
    return { receiver: receiver.value, value: read ? vm.get(receiver.value, name, node) : undefined, skipped: false, put: (next) => vm.set(receiver.value, name, next, node) }
  }
  return { receiver: undefined, value: yield* vm.expr(node, env), skipped: false, put: () => r.unsupported(node, "The assignment target has no modeled reference.") }
}

export const assign = async function* (vm: Vm, node: Expression, env: Environment, value: Value): Code<Value> {
  const ref = yield* reference(vm, node, env, false)
  ref.put(value)
  return value
}

const objectLiteral = async function* (vm: Vm, node: ObjectLiteralExpression, env: Environment): Code<Value> {
  const r = vm.runtime
  const ts = r.ts
  const ref = r.alloc("object")
  const fields = r.object(ref).fields
  for (const item of node.properties) {
    if (ts.isSpreadAssignment(item)) {
      const from = yield* vm.expr(item.expression, env)
      if (!isRef(from)) return r.unsupported(item, "Object spread requires modeled own properties.")
      const other = r.object(from)
      if (other.items !== undefined) for (const [i, value] of other.items.entries()) fields.set(String(i), value)
      for (const [key, value] of other.fields) fields.set(key, value)
    } else if (ts.isPropertyAssignment(item)) fields.set(yield* vm.propertyName(item.name, env), yield* vm.expr(item.initializer, env))
    else if (ts.isShorthandPropertyAssignment(item)) {
      const sym = await r.program.checker.getShorthandAssignmentValueSymbol(item)
      const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
      const key = decl === undefined ? await r.sourceBinding(item.name) : await r.sourceBinding((decl as { name?: Node }).name ?? item.name)
      const cell = env.find(key)
      if (cell === undefined || cell.value === Uninitialized) return r.unsupported(item, "The shorthand property has no initialized binding.")
      fields.set(item.name.text, cell.value)
    } else if (ts.isMethodDeclaration(item)) fields.set(yield* vm.propertyName(item.name, env), r.closure(item, env))
    else return r.unsupported(item, "Object accessors need modeled getter and setter evaluation.")
  }
  return ref
}

const argumentsOf = async function* (vm: Vm, nodes: readonly Expression[], env: Environment): Code<Value[]> {
  const args: Value[] = []
  for (const argument of nodes) {
    if (vm.runtime.ts.isSpreadElement(argument)) args.push(...vm.iterable(yield* vm.expr(argument.expression, env), argument))
    else args.push(yield* vm.expr(argument, env))
  }
  return args
}

export const call = async function* (vm: Vm, node: CallExpression, env: Environment): Code<Value> {
  const ref = yield* reference(vm, node.expression, env)
  if ((ref.skipped && (node.flags & vm.runtime.ts.NodeFlags.OptionalChain) !== 0) || (node.questionDotToken !== undefined && ref.value == null)) return undefined
  const args = yield* argumentsOf(vm, node.arguments, env)
  if (!callable(ref.value)) throw new RuntimeThrow(vm.runtime.error("The call target is not callable"))
  return yield* vm.invoke(ref.value, args, ref.receiver, node)
}

const compound = (vm: Vm, op: SyntaxKind): SyntaxKind | undefined => {
  const k = vm.runtime.ts.SyntaxKind
  const operators = new Map([
    [k.PlusEqualsToken, k.PlusToken],
    [k.MinusEqualsToken, k.MinusToken],
    [k.AsteriskEqualsToken, k.AsteriskToken],
    [k.SlashEqualsToken, k.SlashToken],
    [k.PercentEqualsToken, k.PercentToken],
    [k.AsteriskAsteriskEqualsToken, k.AsteriskAsteriskToken],
    [k.AmpersandEqualsToken, k.AmpersandToken],
    [k.BarEqualsToken, k.BarToken],
    [k.CaretEqualsToken, k.CaretToken],
  ])
  return operators.get(op)
}

const binaryExpression = async function* (vm: Vm, node: import("../../../lang/ts").BinaryExpression, env: Environment): Code<Value> {
  const r = vm.runtime
  const k = r.ts.SyntaxKind
  const op = node.operatorToken.kind
  if (op === k.EqualsToken) {
    const ref = yield* reference(vm, node.left, env, false)
    const result = yield* vm.expr(node.right, env)
    ref.put(result)
    return result
  }
  const combined = compound(vm, op)
  if (combined !== undefined || op === k.AmpersandAmpersandEqualsToken || op === k.BarBarEqualsToken || op === k.QuestionQuestionEqualsToken) {
    const ref = yield* reference(vm, node.left, env)
    if (
      (op === k.AmpersandAmpersandEqualsToken && !r.bool(ref.value)) ||
      (op === k.BarBarEqualsToken && r.bool(ref.value)) ||
      (op === k.QuestionQuestionEqualsToken && ref.value !== null && ref.value !== undefined)
    )
      return ref.value
    const right = yield* vm.expr(node.right, env)
    const result = combined === undefined ? right : binary(vm, combined, ref.value, right, node)
    ref.put(result)
    return result
  }
  const left = yield* vm.expr(node.left, env)
  if ((op === k.AmpersandAmpersandToken && !r.bool(left)) || (op === k.BarBarToken && r.bool(left)) || (op === k.QuestionQuestionToken && left !== null && left !== undefined))
    return left
  const right = yield* vm.expr(node.right, env)
  if (op === k.CommaToken || op === k.AmpersandAmpersandToken || op === k.BarBarToken || op === k.QuestionQuestionToken) return right
  return binary(vm, op, left, right, node)
}

const unary = async function* (vm: Vm, node: import("../../../lang/ts").PrefixUnaryExpression | import("../../../lang/ts").PostfixUnaryExpression, env: Environment): Code<Value> {
  const r = vm.runtime
  const k = r.ts.SyntaxKind
  const op = node.operator
  if (op === k.PlusPlusToken || op === k.MinusMinusToken) {
    const ref = yield* reference(vm, node.operand, env)
    const raw = primitive(vm, ref.value, node)
    const value = typeof raw === "bigint" ? raw : Number(raw)
    const next = typeof value === "bigint" ? value + (op === k.PlusPlusToken ? 1n : -1n) : value + (op === k.PlusPlusToken ? 1 : -1)
    ref.put(next)
    return r.ts.isPostfixUnaryExpression(node) ? value : next
  }
  const value = yield* vm.expr(node.operand, env)
  if (op === k.ExclamationToken) return !r.bool(value)
  const raw = primitive(vm, value, node)
  if (op === k.MinusToken) return typeof raw === "bigint" ? -raw : -Number(raw)
  if (op === k.TildeToken) return typeof raw === "bigint" ? ~raw : ~Number(raw)
  if (typeof raw === "bigint") throw new RuntimeThrow(r.error("Cannot convert a BigInt value to a number"))
  return Number(raw)
}

export const expression = async function* (vm: Vm, raw: Expression, env: Environment): Code<Value> {
  const r = vm.runtime
  const ts = r.ts
  const k = ts.SyntaxKind
  const node = unwrapExpr(ts, raw)
  r.step(node)
  if (node.kind === k.ThisKeyword) {
    if (!env.receiverExact) return r.unsupported(node, "Sloppy-mode this requires the global receiver or primitive boxing.")
    return env.receiver
  }
  if (node.kind === k.NullKeyword) return null
  if (node.kind === k.TrueKeyword || node.kind === k.FalseKeyword) return node.kind === k.TrueKeyword
  if (ts.isLiteralExpression(node)) {
    if (ts.isStringLiteralLike(node)) return node.text
    if (ts.isNumericLiteral(node)) return Number(node.text)
    if (ts.isBigIntLiteral(node)) return BigInt(node.text.slice(0, -1).replaceAll("_", ""))
  }
  if (ts.isIdentifier(node) || ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) return (yield* reference(vm, node, env)).value
  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return r.closure(node, env)
  if (ts.isObjectLiteralExpression(node)) return yield* objectLiteral(vm, node, env)
  if (ts.isArrayLiteralExpression(node)) {
    const items: Value[] = []
    for (const item of node.elements) {
      if (ts.isSpreadElement(item)) items.push(...vm.iterable(yield* vm.expr(item.expression, env), item))
      else items.push(ts.isOmittedExpression(item) ? undefined : yield* vm.expr(item, env))
    }
    return r.alloc("array", { items })
  }
  if (ts.isCallExpression(node)) return yield* call(vm, node, env)
  if (ts.isNewExpression(node)) {
    const target = yield* vm.expr(node.expression, env)
    const args = yield* argumentsOf(vm, node.arguments ?? [], env)
    return yield* vm.construct(target, args, node)
  }
  if (ts.isBinaryExpression(node)) return yield* binaryExpression(vm, node, env)
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) return yield* unary(vm, node, env)
  if (ts.isConditionalExpression(node)) return yield* vm.expr(r.bool(yield* vm.expr(node.condition, env)) ? node.whenTrue : node.whenFalse, env)
  if (ts.isAwaitExpression(node)) {
    const awaited = yield* vm.expr(node.expression, env)
    if (isRef(awaited) && r.object(awaited).promise === undefined && callable(vm.get(awaited, "then", node)))
      return r.unsupported(node, "Await of a custom thenable needs its resolution job.")
    return yield { promise: asPromise(r, awaited), node }
  }
  if (ts.isTemplateExpression(node)) {
    const result: TextPart[] = [{ text: node.head.text, argument: false }]
    let open = false
    for (const part of node.templateSpans) {
      const value = yield* vm.expr(part.expression, env)
      if (isText(value) && value.open) open = true
      result.push({ text: String(primitive(vm, value, part.expression)), argument: true }, { text: part.literal.text, argument: false })
    }
    return { kind: "text", open, parts: result }
  }
  if (ts.isTypeOfExpression(node)) {
    const value = yield* vm.expr(node.expression, env)
    return callable(value) ? "function" : typeof unbox(value)
  }
  if (ts.isVoidExpression(node)) {
    yield* vm.expr(node.expression, env)
    return undefined
  }
  return r.unsupported(node, "Unsupported Node expression " + k[node.kind] + ".")
}
