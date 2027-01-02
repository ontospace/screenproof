import type { BinaryExpression, Expression, Node } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import { Opaque } from "./model"
import {
  Builtin,
  ListValue,
  RecordValue,
  ScriptThrow,
  Unknown,
  identityEquals,
  isScalar,
  known,
  primitive,
  readsOf,
  runAction,
  scalar,
  string,
  truth,
  undef,
  withReads,
  type Primitive,
  type Run,
  type Value,
} from "./values"
import type { Frame, Vm } from "./vm"

interface Reference {
  readonly get: () => Promise<Value> | Run<Value>
  readonly set: (value: Value) => Promise<void> | Run<void>
}

export const indexKey = async function* (
  vm: Vm,
  node: import("../../../lang/ts").PropertyAccessExpression | import("../../../lang/ts").ElementAccessExpression,
  frame: Frame
): Run<string> {
  return vm.ts.isPropertyAccessExpression(node) ? node.name.text : string(yield* vm.eval(node.argumentExpression, frame), node.argumentExpression)
}

export const reference = async function* (vm: Vm, expr: Expression, frame: Frame): Run<Reference> {
  const { ts } = vm
  const node = unwrapExpr(ts, expr)
  if (ts.isIdentifier(node)) {
    return {
      get: async () => await vm.lookup(node, frame),
      set: async (value) => await vm.assign(node, value, frame),
    }
  }
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    const receiver = yield* vm.eval(node.expression, frame)
    const key = yield* indexKey(vm, node, frame)
    return {
      get: () => vm.get(receiver, key, node, frame),
      set: (value) => vm.set(receiver, key, value, node, frame),
    }
  }
  throw new Opaque(node, "Assignment targets an unsupported destructuring or reference.")
}

export const argumentsOf = async function* (vm: Vm, expression: readonly Expression[], frame: Frame): Run<Value[]> {
  const result: Value[] = []
  for (const item of expression) {
    if (vm.ts.isOmittedExpression(item)) result.push(undef)
    else if (vm.ts.isSpreadElement(item)) {
      const spread = yield* vm.eval(item.expression, frame)
      if (spread instanceof ListValue) result.push(...spread.elements)
      else if (isScalar(spread) && typeof spread.raw === "string") result.push(...[...spread.raw].map((ch) => scalar(ch, spread.reads, spread.weak)))
      else throw new Opaque(item, "Spread depends on an unresolved iterator.")
    } else result.push(yield* vm.eval(item, frame))
  }
  return result
}

const arithmetic = (op: string, a: Primitive, b: Primitive, node: Node): Primitive => {
  if (op === "+" && (typeof a === "string" || typeof b === "string")) return String(a) + String(b)
  if (typeof a === "bigint" || typeof b === "bigint") {
    if (typeof a !== "bigint" || typeof b !== "bigint") throw new ScriptThrow(undefined, "TypeError", "Cannot mix BigInt and number")
    try {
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
        case "&":
          return a & b
        case "|":
          return a | b
        case "^":
          return a ^ b
        case "<<":
        case ">>":
          if (b < -1024n || b > 1024n) throw new Opaque(node, "BigInt shift exceeds the projection's allocation bound.")
          return op === "<<" ? a << b : a >> b
        default:
          throw new Opaque(node, `Unsupported BigInt operator ${op}.`)
      }
    } catch (error) {
      if (error instanceof RangeError) throw new ScriptThrow(undefined, "RangeError", error.message)
      throw error
    }
  }
  const n = Number(a)
  const m = Number(b)
  switch (op) {
    case "+":
      return n + m
    case "-":
      return n - m
    case "*":
      return n * m
    case "/":
      return n / m
    case "%":
      return n % m
    case "**":
      return n ** m
    case "&":
      return n & m
    case "|":
      return n | m
    case "^":
      return n ^ m
    case "<<":
      return n << m
    case ">>":
      return n >> m
    case ">>>":
      return n >>> m
    default:
      throw new Opaque(node, `Unsupported numeric operator ${op}.`)
  }
}

const compare = (op: string, a: Primitive, b: Primitive, node: Node): boolean => {
  switch (op) {
    // Use the host language's actual primitive coercions, including NaN, -0 and bigint.
    case "<":
      return (a as number) < (b as number)
    case ">":
      return (a as number) > (b as number)
    case "<=":
      return (a as number) <= (b as number)
    case ">=":
      return (a as number) >= (b as number)
    case "==":
      return a == b
    case "!=":
      return a != b
    default:
      throw new Opaque(node, `Unsupported comparison operator ${op}.`)
  }
}

const nullish = (value: Value): boolean => isScalar(value) && value.raw == null
const operations = new Set(["+", "-", "*", "/", "%", "**", "&", "|", "^", "<<", ">>", ">>>"])
const comparisons = new Set(["<", ">", "<=", ">=", "==", "!="])

const operation = (op: string, left: Value, right: Value, node: Node): Value => {
  if (op === "===" || op === "!==") {
    const equality = identityEquals(left, right, node)
    return op === "===" ? equality : scalar(!equality.raw, equality.reads, equality.weak)
  }
  if ((op === "==" || op === "!=") && (nullish(left) || nullish(right))) {
    const equality = nullish(left) && nullish(right)
    return scalar(op === "==" ? equality : !equality, [...readsOf(left), ...readsOf(right)])
  }
  if (op === "instanceof" && right instanceof Builtin && left instanceof RecordValue) return scalar(left.type === right.name || (left.type === "error" && right.name === "Error"))
  const a = primitive(left, node)
  const b = primitive(right, node)
  const value = comparisons.has(op) ? compare(op, a.raw, b.raw, node) : arithmetic(op, a.raw, b.raw, node)
  return scalar(value, [...a.reads, ...b.reads], a.weak || b.weak)
}

const binary = async function* (vm: Vm, node: BinaryExpression, frame: Frame): Run {
  const op = node.operatorToken.getText()
  if (op === "=" || (op.endsWith("=") && (operations.has(op.slice(0, -1)) || ["&&=", "||=", "??="].includes(op)))) {
    const target = yield* vm.reference(node.left, frame)
    let result: Value
    if (op === "=") result = yield* vm.eval(node.right, frame)
    else {
      const left = yield* runAction(target.get())
      if ((op === "&&=" && !truth(left, node)) || (op === "||=" && truth(left, node)) || (op === "??=" && !nullish(left))) return left
      const right = yield* vm.eval(node.right, vm.branch(frame, left))
      result = ["&&=", "||=", "??="].includes(op) ? right : operation(op.slice(0, -1), left, right, node)
    }
    yield* runAction(target.set(result))
    return result
  }
  const left = yield* vm.eval(node.left, frame)
  if (op === "&&") return truth(left, node.left) ? withReads(yield* vm.eval(node.right, vm.branch(frame, left)), readsOf(left)) : left
  if (op === "||") return truth(left, node.left) ? left : withReads(yield* vm.eval(node.right, vm.branch(frame, left)), readsOf(left))
  if (op === "??") return nullish(known(left, node.left)) ? withReads(yield* vm.eval(node.right, vm.branch(frame, left)), readsOf(left)) : left
  const right = yield* vm.eval(node.right, frame)
  return op === "," ? right : operation(op, left, right, node)
}

export const evaluate = async function* (vm: Vm, expression: Expression, frame: Frame): Run {
  vm.schedule.tick()
  const { ts } = vm
  const e = unwrapExpr(ts, expression)
  const K = ts.SyntaxKind
  if (e.kind === K.NullKeyword) return scalar(null)
  if (e.kind === K.TrueKeyword || e.kind === K.FalseKeyword) return scalar(e.kind === K.TrueKeyword)
  if (e.kind === K.ThisKeyword) return frame.thisValue
  if (ts.isStringLiteralLike(e)) return scalar(e.text)
  if (ts.isNumericLiteral(e)) return scalar(Number(e.text))
  if (ts.isBigIntLiteral(e)) return scalar(BigInt(e.text.slice(0, -1)))
  if (ts.isIdentifier(e)) return await vm.lookup(e, frame)
  if (ts.isMetaProperty(e) && e.keywordToken === K.ImportKeyword) return vm.importMeta(e)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return await vm.closure(e, frame)
  if (ts.isArrayLiteralExpression(e)) return new ListValue(yield* argumentsOf(vm, e.elements, frame))
  if (ts.isObjectLiteralExpression(e)) {
    const object = new RecordValue()
    for (const field of e.properties) {
      if (ts.isSpreadAssignment(field)) {
        const source = yield* vm.eval(field.expression, frame)
        if (!(source instanceof RecordValue) || source.type !== "object") throw new Opaque(field, "Object spread needs a known plain object.")
        for (const key of source.properties.keys()) object.properties.set(key, yield* vm.get(source, key, field, frame))
        continue
      }
      const key = yield* vm.property(field.name, frame)
      if (key === "__proto__") throw new Opaque(field, "Object literal prototype changes need prototype semantics.")
      if (ts.isPropertyAssignment(field)) object.properties.set(key, yield* vm.eval(field.initializer, frame))
      else if (ts.isShorthandPropertyAssignment(field)) object.properties.set(key, await vm.lookup(field.name, frame, true))
      else if (ts.isMethodDeclaration(field)) object.properties.set(key, await vm.closure(field, frame))
      else throw new Opaque(field, "Object getters and setters need prototype semantics.")
    }
    return object
  }
  if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
    const receiver = yield* vm.eval(e.expression, frame)
    if (e.questionDotToken !== undefined && nullish(receiver)) return undef
    if (ts.isOptionalChain(e) && e.questionDotToken === undefined && nullish(receiver)) throw new Opaque(e, "A continued optional chain needs short-circuit identity.")
    return yield* vm.get(receiver, yield* indexKey(vm, e, frame), e, frame)
  }
  if (ts.isNewExpression(e)) {
    const callee = yield* vm.eval(e.expression, frame)
    return yield* vm.construct(callee, yield* argumentsOf(vm, e.arguments ?? [], frame), e, frame)
  }
  if (ts.isCallExpression(e)) {
    const target = unwrapExpr(ts, e.expression)
    let receiver: Value = undef
    let callee: Value
    if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
      receiver = yield* vm.eval(target.expression, frame)
      if (target.questionDotToken !== undefined && nullish(receiver)) return undef
      if (ts.isOptionalChain(target) && target.questionDotToken === undefined && nullish(receiver))
        throw new Opaque(e, "A continued optional call chain needs short-circuit identity.")
      callee = yield* vm.get(receiver, yield* indexKey(vm, target, frame), target, frame)
    } else callee = yield* vm.eval(target, frame)
    if (e.questionDotToken !== undefined && nullish(callee)) return undef
    return yield* vm.invoke(callee, yield* argumentsOf(vm, e.arguments, frame), receiver, e, frame)
  }
  if (ts.isAwaitExpression(e)) return yield* vm.await(yield* vm.eval(e.expression, frame), e)
  if (ts.isBinaryExpression(e)) return yield* binary(vm, e, frame)
  if (ts.isConditionalExpression(e)) {
    const test = yield* vm.eval(e.condition, frame)
    return withReads(yield* vm.eval(truth(test, e.condition) ? e.whenTrue : e.whenFalse, vm.branch(frame, test)), readsOf(test))
  }
  if (ts.isVoidExpression(e)) {
    yield* vm.eval(e.expression, frame)
    return undef
  }
  if (ts.isTypeOfExpression(e)) {
    const value = yield* vm.eval(e.expression, frame)
    if (value instanceof Unknown) throw new Opaque(e, value.reason)
    if (isScalar(value)) return scalar(value.raw === null ? "object" : typeof value.raw, value.reads, value.weak)
    return scalar(vm.callable(value) ? "function" : "object")
  }
  if (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) {
    if (e.operator === K.PlusPlusToken || e.operator === K.MinusMinusToken) {
      const target = yield* vm.reference(e.operand, frame)
      const previous = primitive(yield* runAction(target.get()), e.operand)
      const numeric = typeof previous.raw === "bigint" ? previous.raw : Number(previous.raw)
      const amount = typeof numeric === "bigint" ? 1n : 1
      const next = scalar(arithmetic(e.operator === K.PlusPlusToken ? "+" : "-", numeric, amount, e), previous.reads, previous.weak)
      yield* runAction(target.set(next))
      return ts.isPostfixUnaryExpression(e) ? scalar(numeric, previous.reads, previous.weak) : next
    }
    const value = yield* vm.eval(e.operand, frame)
    if (e.operator === K.ExclamationToken) return scalar(!truth(value, e), readsOf(value))
    const atom = primitive(value, e)
    const arg = atom.raw
    if (e.operator === K.MinusToken) return scalar(typeof arg === "bigint" ? -arg : -Number(arg), atom.reads, atom.weak)
    if (e.operator === K.PlusToken && typeof arg !== "bigint") return scalar(Number(arg), atom.reads, atom.weak)
    if (e.operator === K.TildeToken) return scalar(typeof arg === "bigint" ? ~arg : ~Number(arg), atom.reads, atom.weak)
    throw new Opaque(e, "Unsupported unary coercion.")
  }
  if (ts.isTemplateExpression(e)) {
    let result = e.head.text
    const reads: number[] = []
    for (const span of e.templateSpans) {
      const value = yield* vm.eval(span.expression, frame)
      result += string(value, span.expression) + span.literal.text
      reads.push(...readsOf(value))
    }
    return scalar(result, reads)
  }
  throw new Opaque(e, `Cannot lower ${K[e.kind]} in a browser expression.`)
}
