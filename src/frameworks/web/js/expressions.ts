import { flatMapAsync } from "../../../lang/ts/async"
import type { BinaryExpression, Expression, Identifier, Node, ObjectLiteralElementLike, PropertyName } from "../../../lang/ts"
import { SYNTHETIC_LIB_PATH } from "../../../verify/ts-dataflow/lib-source"
import {
  bool,
  intrinsic,
  isKind,
  noProperties,
  nullish,
  num,
  scalar,
  step,
  then,
  unknown,
  widen,
  type Engine,
  type Frame,
  type Model,
  type ObjectKey,
  type State,
  type Steps,
  type Value,
} from "./model"
import { inputTerm } from "./numeric"
import { getKey, numericLiteral, resourceAccess, weakAccess } from "./obligations"
import { binary, runtimeType, toText, truth, unaryOperator } from "./operators"

const globalNames = new Set([
  "JSON",
  "Date",
  "Number",
  "BigInt",
  "Boolean",
  "Array",
  "RegExp",
  "String",
  "Map",
  "Set",
  "WeakRef",
  "Promise",
  "Symbol",
  "Math",
  "Object",
  "Error",
  "SuppressedError",
  "TypeError",
  "RangeError",
  "parseInt",
  "parseFloat",
  "isNaN",
  "isFinite",
  "globalThis",
  "console",
  "setTimeout",
  "clearTimeout",
  "queueMicrotask",
])
const namespaced = new Set(["JSON", "Date", "Number", "String", "Array", "BigInt", "Promise", "Math", "Object", "RegExp", "console"])
export const symbolDispose = Symbol.dispose
export const symbolAsyncDispose = Symbol.asyncDispose

const hasLocalDeclaration = async (model: Model, node: Node): Promise<boolean> => {
  const d = (await model.program.symbolOf(node))?.declarations
  return d?.some((item) => item.getSourceFile().fileName !== SYNTHETIC_LIB_PATH) ?? false
}

export const readIdentifier = async (model: Model, node: Identifier, s: State, f: Frame): Promise<Value> => {
  const cell = await model.cell(node, f.env)
  if (cell !== undefined && s.cells.has(cell)) {
    const value = s.cells.get(cell)
    return isKind(value, "text") ? (s.samples.get(value.id) ?? value) : value
  }
  if (!(await hasLocalDeclaration(model, node))) {
    if (node.text === "undefined") return undefined
    if (node.text === "NaN") return num(NaN)
    if (node.text === "Infinity") return num(Infinity)
    if (globalNames.has(node.text)) return intrinsic(node.text)
  }
  return unknown(`Binding '${node.text}' has no value on the modeled path.`)
}

const arrayIndex = (key: ObjectKey): number | undefined => {
  if (typeof key !== "string" || key === "") return undefined
  const n = Number(key)
  return Number.isInteger(n) && n >= 0 && n < 0xffffffff && String(n) === key ? n : undefined
}

const numberFields: Readonly<Record<string, number>> = {
  MAX_SAFE_INTEGER: Number.MAX_SAFE_INTEGER,
  MIN_SAFE_INTEGER: Number.MIN_SAFE_INTEGER,
  EPSILON: Number.EPSILON,
  MAX_VALUE: Number.MAX_VALUE,
  MIN_VALUE: Number.MIN_VALUE,
  POSITIVE_INFINITY: Infinity,
  NEGATIVE_INFINITY: -Infinity,
  NaN,
}
const methodsByKind: Readonly<Record<string, ReadonlySet<string>>> = {
  array: new Set(["sort", "toSorted", "slice", "push", "pop", "shift", "unshift", "at", "join", "reverse", "concat"]),
  regexp: new Set(["test", "exec", "compile"]),
  weak: new Set(["deref"]),
  map: new Set(["set", "get", "has", "delete", "clear"]),
  set: new Set(["add", "has", "delete", "clear"]),
}
const stringMethods = new Set([
  "slice",
  "substring",
  "charAt",
  "charCodeAt",
  "codePointAt",
  "includes",
  "startsWith",
  "endsWith",
  "trim",
  "toString",
  "isWellFormed",
  "toWellFormed",
  "concat",
  "repeat",
])

export const readMember = (model: Model, state: State, node: Node, receiver: Value, key: ObjectKey, optional = false): Value => {
  if (isKind(receiver, "ref") || isKind(receiver, "weak-missing")) weakAccess(model, state, node, receiver, optional)
  if (nullish(receiver)) return optional ? undefined : { kind: "exception", value: `TypeError: reading ${String(key)} of nullish value` }
  if (isKind(receiver, "ref")) {
    const object = state.heap.get(receiver.id)
    if (object === undefined) return unknown("The allocated object is absent from the current heap.")
    resourceAccess(model, state, node, receiver)
    if (object.properties.has(key)) return object.properties.get(key)
    const index = arrayIndex(key)
    if (object.elements !== undefined) {
      if (key === "length") return num(object.elements.length)
      if (index !== undefined) return object.elements[index]
    }
    const regex = object.regex
    if (regex !== undefined) {
      if (key === "lastIndex") return regex.lastIndex
      if (key === "source") return regex.source
      if (key === "flags") return regex.flags
      if (key === "global") return bool(regex.flags.includes("g"))
      if (key === "sticky") return bool(regex.flags.includes("y"))
    }
    return typeof key === "string" && methodsByKind[object.kind]?.has(key) ? intrinsic(`${object.kind}.${key}`, receiver) : undefined
  }
  if (isKind(receiver, "intrinsic") && typeof key === "string") {
    if (key === "call") return intrinsic("function.call")
    if (receiver.name === "Array.prototype" && methodsByKind.array?.has(key)) return intrinsic(`array.${key}`)
    if (receiver.name === "RegExp.prototype" && methodsByKind.regexp?.has(key)) return intrinsic(`regexp.${key}`)
    if (receiver.name === "globalThis" && globalNames.has(key)) return intrinsic(key)
    if (receiver.name === "Symbol") {
      if (key === "dispose") return symbolDispose
      if (key === "asyncDispose") return symbolAsyncDispose
      if (key === "iterator") return Symbol.iterator
    }
    if (receiver.name === "Number" && Object.hasOwn(numberFields, key)) return num(numberFields[key]!)
    if (namespaced.has(receiver.name)) return intrinsic(`${receiver.name}.${key}`, receiver)
  }
  if (typeof receiver === "string" || isKind(receiver, "text")) {
    if (typeof key === "string" && stringMethods.has(key)) return intrinsic(`string.${key}`, receiver)
    if (isKind(receiver, "text") && key === "length") {
      const externalKey = `${receiver.id}:length`
      const existing = state.externals.get(externalKey)
      if (isKind(existing, "number")) return existing
      const term = inputTerm<number>({ id: `f${model.id()}`, name: receiver.name, sort: "number", textId: receiver.id, stringLength: true })
      const length = num({ ...term, lengthOf: receiver.id })
      state.externals.set(externalKey, length)
      return length
    }
    if (typeof receiver === "string") {
      if (key === "length") return num(receiver.length)
      const index = arrayIndex(key)
      if (index !== undefined) return receiver[index]
    }
  }
  if (isKind(receiver, "number-array") && (key === "sort" || key === "toSorted")) return intrinsic(`array.${key}`, receiver)
  if (typeof receiver === "bigint" && key === "toString") return intrinsic("bigint.toString", receiver)
  if (isKind(receiver, "number") && key === "toString") return intrinsic("number.toString", receiver)
  if (isKind(receiver, "function") && key === "call") return intrinsic("function.call", receiver)
  if (isKind(receiver, "unknown")) return receiver
  return unknown(`Property '${String(key)}' is unavailable on this value.`)
}

type Member = { readonly base: Value; readonly key: ObjectKey }
const isMember = (value: Member | Value): value is Member => typeof value === "object" && value !== null && "base" in value
const shortCircuit = Symbol("optional chain short circuit")
const chainResult = (model: Model, node: Expression, value: Value): Value => {
  const parent = node.parent
  return value === shortCircuit && !(parent !== undefined && model.ts.isOptionalChain(parent) && parent.expression === node) ? undefined : value
}
const member = async (engine: Engine, node: Expression, state: State, frame: Frame): Promise<Steps<Member | Value>> => {
  const { ts } = engine.model
  if (!ts.isPropertyAccessExpression(node) && !ts.isElementAccessExpression(node)) return step(state, unknown("This expression is not a member reference."))
  const out: Steps<Member | Value> = []
  for (const { state: s, value: base } of await engine.eval(node.expression, state, frame)) {
    if (isKind(base, "exception")) {
      out.push({ state: s, value: base })
      continue
    }
    if (base === shortCircuit || (node.questionDotToken !== undefined && nullish(base))) {
      if (base !== shortCircuit) weakAccess(engine.model, s, node, base, true)
      out.push({ state: s, value: shortCircuit })
      continue
    }
    if (ts.isPropertyAccessExpression(node)) out.push({ state: s, value: { base, key: node.name.text } })
    else
      for (const { state: after, value } of await engine.eval(node.argumentExpression, s, frame)) {
        const key = getKey(value)
        out.push({ state: after, value: isKind(value, "exception") ? value : key === undefined ? unknown("The computed property key is unresolved.") : { base, key } })
      }
  }
  return out
}

export const writeMember = (model: Model, s: State, base: Value, key: ObjectKey, value: Value): State => {
  if (!isKind(base, "ref")) return widen(s, `The write to ${String(key)} can change behavior outside the modeled heap.`)
  const object = s.heap.get(base.id)
  if (object === undefined) return widen(s, "The assignment target is absent from the modeled heap.")
  if (object.regex !== undefined && key === "lastIndex") {
    s.heap.set(base.id, { ...object, regex: { ...object.regex, lastIndex: value } })
    return s
  }
  const index = arrayIndex(key)
  if (object.elements !== undefined && (index !== undefined || key === "length")) {
    const size = key === "length" ? scalar(value) : Math.max(object.elements.length, (index ?? 0) + 1)
    if (typeof size !== "number" || size < 0 || size > 256 || !Number.isInteger(size)) return widen(s, "Array length is outside the concrete heap projection.")
    const elements = Array.from({ length: size }, (_, i) => (i === index ? value : object.elements?.[i]))
    s.heap.set(base.id, { ...object, elements })
    return s
  }
  const properties = new Map(object.properties)
  properties.set(key, value)
  s.heap.set(base.id, { ...object, properties })
  return s
}

const assign = async (engine: Engine, node: BinaryExpression, s: State, f: Frame, op?: import("../../../lang/ts").SyntaxKind): Promise<Steps> => {
  const { ts } = engine.model
  const left = node.left
  if (ts.isIdentifier(left)) {
    const key = await engine.model.cell(left, f.env)
    const previous = op === undefined ? undefined : await readIdentifier(engine.model, left, s, f)
    return await then(await engine.eval(node.right, s, f), async (rhs, after) => {
      const value = op === undefined ? rhs : binary(engine.model, after, op, previous, rhs)
      if (key === undefined) return step(widen(after, `Assignment to '${left.text}' is outside this lexical scope.`), value)
      const decl = (await engine.model.program.symbolOf(left))?.valueDeclaration
      if (decl !== undefined && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0) {
        return step(after, { kind: "exception", value: "TypeError: assignment to constant" })
      }
      if (!isKind(value, "exception")) after.cells.set(key, value)
      return step(after, value)
    })
  }
  return await flatMapAsync(await member(engine, left, s, f), async ({ state, value: location }) => {
    if (!isMember(location)) return step(isKind(location, "exception") ? state : widen(state, "An assignment target could not be resolved."), location)
    const old = op === undefined ? undefined : readMember(engine.model, state, left, location.base, location.key)
    return await then(await engine.eval(node.right, state, f), async (newValue, after) => {
      const result = op === undefined ? newValue : binary(engine.model, after, op, old, newValue)
      return step(isKind(result, "exception") ? after : writeMember(engine.model, after, location.base, location.key, result), result)
    })
  })
}

const update = async (engine: Engine, operand: Expression, increment: boolean, prefix: boolean, state: State, frame: Frame): Promise<Steps> => {
  const { model } = engine
  const op = increment ? model.ts.SyntaxKind.PlusToken : model.ts.SyntaxKind.MinusToken
  const calculate = (value: Value, s: State): Value => {
    if (!isKind(value, "number") && !isKind(value, "integer") && typeof value !== "bigint") return unknown("The increment operand needs ToNumeric coercion.")
    return binary(model, s, op, value, isKind(value, "integer") || typeof value === "bigint" ? 1n : num(1))
  }
  if (model.ts.isIdentifier(operand)) {
    const key = await model.cell(operand, frame.env)
    if (key === undefined) return step(widen(state, "Increment target has no resolved lexical binding."), unknown("Unknown increment target."))
    const declaration = (await model.program.symbolOf(operand))?.valueDeclaration
    if (
      declaration !== undefined &&
      model.ts.isVariableDeclaration(declaration) &&
      model.ts.isVariableDeclarationList(declaration.parent) &&
      (declaration.parent.flags & model.ts.NodeFlags.Const) !== 0
    )
      return step(state, { kind: "exception", value: "TypeError: increment of constant" })
    const before = await readIdentifier(model, operand, state, frame),
      after = calculate(before, state)
    if (!isKind(after, "exception")) state.cells.set(key, after)
    return step(state, prefix || isKind(after, "exception") ? after : before)
  }
  return (await member(engine, operand, state, frame)).map(({ state: s, value: location }) => {
    if (!isMember(location)) return { state: widen(s, "An increment target is unresolved."), value: location }
    const before = readMember(model, s, operand, location.base, location.key),
      after = calculate(before, s)
    return { state: isKind(after, "exception") ? s : writeMember(model, s, location.base, location.key, after), value: prefix || isKind(after, "exception") ? after : before }
  })
}

export const expressions = async (engine: Engine, nodes: readonly Expression[], state: State, frame: Frame): Promise<Steps<readonly Value[]>> => {
  let out: Steps<readonly Value[]> = step(state, [])
  for (const node of nodes)
    out = await flatMapAsync(out, async ({ state: s, value }) => {
      if (isKind(value.at(-1), "exception")) return step(s, value)
      if (engine.model.ts.isSpreadElement(node)) {
        return (await engine.eval(node.expression, s, frame)).map(({ state: after, value: spread }) => {
          const elems = isKind(spread, "ref") ? after.heap.get(spread.id)?.elements : typeof spread === "string" ? [...spread] : undefined
          return { state: after, value: elems === undefined ? [...value, unknown("A spread operand has no modeled iterator.")] : [...value, ...elems] }
        })
      }
      return (await engine.eval(node, s, frame)).map((entry) => ({ state: entry.state, value: [...value, entry.value] }))
    })
  return out
}

const staticName = (model: Model, node: PropertyName): ObjectKey | undefined => {
  const { ts } = model
  return ts.isIdentifier(node) || ts.isNumericLiteral(node) || ts.isStringLiteralLike(node) ? node.text : undefined
}
const propertyValue = async (engine: Engine, state: State, frame: Frame, node: ObjectLiteralElementLike): Promise<Steps> => {
  const { ts } = engine.model
  if (ts.isPropertyAssignment(node)) return await engine.eval(node.initializer, state, frame)
  if (ts.isShorthandPropertyAssignment(node)) {
    const symbol = await engine.model.program.checker.getShorthandAssignmentValueSymbol(node)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    const name = declaration !== undefined && "name" in declaration ? declaration.name : undefined
    return step(
      state,
      await readIdentifier(
        engine.model,
        name !== undefined && name !== null && typeof name === "object" && "kind" in name && ts.isIdentifier(name as Node) ? (name as Identifier) : node.name,
        state,
        frame
      )
    )
  }
  if (ts.isMethodDeclaration(node)) return step(state, { kind: "function", node, env: frame.env, arrow: false })
  return step(widen(state, "An object member needs getter, setter, or spread semantics."), unknown("The object member value is not resolved."))
}
const objectLiteral = async (engine: Engine, properties: readonly ObjectLiteralElementLike[], state: State, frame: Frame): Promise<Steps> => {
  const model = engine.model
  let builds: Steps<ReadonlyMap<ObjectKey, Value>> = step(state, new Map())
  for (const node of properties)
    builds = await flatMapAsync(builds, async ({ state: s, value }) => {
      if (model.ts.isSpreadAssignment(node))
        return (await engine.eval(node.expression, s, frame)).map(({ state: after, value: spread }) => {
          const object = isKind(spread, "ref") ? after.heap.get(spread.id) : undefined
          if (object?.kind === "record") return { state: after, value: new Map([...value, ...object.properties]) }
          return { state: widen(after, "Object spreading has an unresolved source or getters."), value }
        })
      if (node.name === undefined) return step(widen(s, "A property has no resolved key."), value)
      const name = node.name
      const keys = model.ts.isComputedPropertyName(name)
        ? (await engine.eval(name.expression, s, frame)).map(({ state: after, value: key }) => ({ state: after, value: getKey(key) }))
        : step(s, staticName(model, name))
      return await flatMapAsync(keys, async ({ state: atKey, value: key }) =>
        key === undefined || key === "__proto__"
          ? step(widen(atKey, "An object key or prototype is unresolved."), value)
          : (await propertyValue(engine, atKey, frame, node)).map(({ state: atValue, value: prop }) => ({ state: atValue, value: new Map([...value, [key, prop]]) }))
      )
    })
  return builds.map(({ state: s, value }) => {
    const failure = [...value.values()].find((v) => isKind(v, "exception"))
    return { state: s, value: failure ?? model.alloc(s, { kind: "record", properties: value }) }
  })
}

const logical = async (engine: Engine, node: BinaryExpression, s: State, f: Frame): Promise<Steps> =>
  await then(await engine.eval(node.left, s, f), async (left, state) => {
    const k = engine.model.ts.SyntaxKind
    const op = node.operatorToken.kind
    if (op === k.QuestionQuestionToken) {
      if (isKind(left, "unknown")) return step(widen(state, "Nullish coalescing uses an unresolved left operand."), left)
      return nullish(left) ? await engine.eval(node.right, state, f) : step(state, left)
    }
    const condition = truth(engine.model, state, left)
    if (condition === undefined) return step(widen(state, "Short-circuit control depends on an unresolved value."), unknown("Short-circuit result is unresolved."))
    const [onTrue, onFalse] = engine.model.split(state, condition, node.left)
    const right = op === k.AmpersandAmpersandToken ? onTrue : onFalse
    const skipped = op === k.AmpersandAmpersandToken ? onFalse : onTrue
    return [...(skipped === undefined ? [] : step(skipped, left)), ...(right === undefined ? [] : await engine.eval(node.right, right, f))]
  })

const evalCall = async (engine: Engine, node: import("../../../lang/ts").CallExpression | import("../../../lang/ts").NewExpression, s: State, f: Frame): Promise<Steps> => {
  const { ts } = engine.model
  const target = node.expression
  const memberCall = ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)
  const lanes = memberCall ? await member(engine, target, s, f) : await engine.eval(target, s, f)
  return await flatMapAsync(lanes, async ({ state, value }) => {
    const receiver = isMember(value) ? value.base : undefined
    let callee = isMember(value) ? readMember(engine.model, state, target, receiver, value.key) : value
    if (isKind(callee, "exception")) return step(state, callee)
    if (callee === shortCircuit || (ts.isCallExpression(node) && node.questionDotToken !== undefined && nullish(callee)))
      return step(state, chainResult(engine.model, node, shortCircuit))
    if (ts.isNewExpression(node) && isKind(callee, "intrinsic")) callee = intrinsic(`new ${callee.name}`)
    return await flatMapAsync(await expressions(engine, node.arguments ?? [], state, f), async ({ state: after, value: args }) => {
      const failure = args.find((argument) => isKind(argument, "exception"))
      let parent = node.parent
      while (parent !== undefined && (ts.isParenthesizedExpression(parent) || ts.isAsExpression(parent) || ts.isNonNullExpression(parent))) parent = parent.parent
      return failure === undefined
        ? await engine.invoke(callee, args, receiver, after, { ...f, awaited: parent !== undefined && ts.isAwaitExpression(parent) }, node)
        : step(after, failure)
    })
  })
}

export const evaluate = async (engine: Engine, node: Expression, state: State, frame: Frame): Promise<Steps> => {
  const { model } = engine
  const { ts } = model
  const k = ts.SyntaxKind
  model.tick()
  if (ts.isNonNullExpression(node))
    return await then(await engine.eval(node.expression, state, frame), async (v, s) => {
      weakAccess(model, s, node, v, false)
      return step(s, v)
    })
  if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isSatisfiesExpression(node))
    return await engine.eval(node.expression, state, frame)
  if (ts.isIdentifier(node)) return step(state, await readIdentifier(model, node, state, frame))
  if (ts.isNumericLiteral(node)) return step(state, num(numericLiteral(node.getText())))
  if (ts.isBigIntLiteral(node)) return step(state, BigInt(node.text.replaceAll("_", "").slice(0, -1)))
  if (ts.isStringLiteralLike(node)) return step(state, node.text)
  if (node.kind === k.TrueKeyword || node.kind === k.FalseKeyword) return step(state, bool(node.kind === k.TrueKeyword))
  if (node.kind === k.NullKeyword) return step(state, null)
  if (node.kind === k.ThisKeyword) return step(state, frame.env.thisValue)
  if (ts.isRegularExpressionLiteral(node)) {
    const slash = node.text.lastIndexOf("/")
    return step(
      state,
      model.alloc(state, {
        kind: "regexp",
        properties: noProperties,
        regex: { source: node.text.slice(1, slash), flags: node.text.slice(slash + 1), lastIndex: num(0), uses: 0 },
      })
    )
  }
  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return step(state, { kind: "function", node, env: frame.env, arrow: ts.isArrowFunction(node) })
  if (ts.isObjectLiteralExpression(node)) return await objectLiteral(engine, node.properties, state, frame)
  if (ts.isArrayLiteralExpression(node))
    return (await expressions(engine, node.elements, state, frame)).map(({ state: s, value }) => ({
      state: s,
      value: value.find((v) => isKind(v, "exception")) ?? model.alloc(s, { kind: "array", properties: noProperties, elements: value }),
    }))
  if (node.kind === k.OmittedExpression) return step(state, undefined)
  if (ts.isCallExpression(node) || ts.isNewExpression(node)) return await evalCall(engine, node, state, frame)
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node))
    return (await member(engine, node, state, frame)).map(({ state: s, value }) => ({
      state: s,
      value: isMember(value) ? readMember(model, s, node, value.base, value.key) : chainResult(model, node, value),
    }))
  if (ts.isPostfixUnaryExpression(node)) return await update(engine, node.operand, node.operator === k.PlusPlusToken, false, state, frame)
  if (ts.isPrefixUnaryExpression(node) && (node.operator === k.PlusPlusToken || node.operator === k.MinusMinusToken))
    return await update(engine, node.operand, node.operator === k.PlusPlusToken, true, state, frame)
  if (ts.isPrefixUnaryExpression(node)) return await then(await engine.eval(node.operand, state, frame), async (v, s) => step(s, unaryOperator(model, s, node.operator, v)))
  if (ts.isVoidExpression(node)) return await then(await engine.eval(node.expression, state, frame), async (_, s) => step(s, undefined))
  if (ts.isTypeOfExpression(node)) return await then(await engine.eval(node.expression, state, frame), async (v, s) => step(s, runtimeType(v)))
  if (ts.isAwaitExpression(node)) return await then(await engine.eval(node.expression, state, frame), async (v, s) => await engine.awaitValue(v, s, frame))
  if (ts.isConditionalExpression(node))
    return await then(await engine.eval(node.condition, state, frame), async (v, s) => {
      const test = truth(model, s, v)
      if (test === undefined) return step(widen(s, "A conditional branch depends on an unresolved value."), unknown("Conditional result is unresolved."))
      const [yes, no] = model.split(s, test, node.condition)
      return [...(yes === undefined ? [] : await engine.eval(node.whenTrue, yes, frame)), ...(no === undefined ? [] : await engine.eval(node.whenFalse, no, frame))]
    })
  if (ts.isBinaryExpression(node)) {
    const op = node.operatorToken.kind
    if (op === k.EqualsToken) return await assign(engine, node, state, frame)
    if (op === k.PlusEqualsToken || op === k.MinusEqualsToken || op === k.AsteriskEqualsToken || op === k.SlashEqualsToken || op === k.PercentEqualsToken) {
      const base = {
        [k.PlusEqualsToken]: k.PlusToken,
        [k.MinusEqualsToken]: k.MinusToken,
        [k.AsteriskEqualsToken]: k.AsteriskToken,
        [k.SlashEqualsToken]: k.SlashToken,
        [k.PercentEqualsToken]: k.PercentToken,
      }[op]
      return await assign(engine, node, state, frame, base)
    }
    if (op === k.AmpersandAmpersandToken || op === k.BarBarToken || op === k.QuestionQuestionToken) return await logical(engine, node, state, frame)
    return await then(
      await engine.eval(node.left, state, frame),
      async (a, s) => await then(await engine.eval(node.right, s, frame), async (b, after) => step(after, op === k.CommaToken ? b : binary(model, after, op, a, b)))
    )
  }
  if (ts.isTemplateExpression(node)) {
    const parts = await expressions(
      engine,
      node.templateSpans.map((span) => span.expression),
      state,
      frame
    )
    return parts.map(({ state: s, value: values }) => {
      let text = node.head.text
      for (let i = 0; i < values.length; i++) {
        const value = values[i]
        if (isKind(value, "exception")) return { state: s, value }
        const converted = toText(value)
        if (typeof converted !== "string") return { state: s, value: unknown("Template substitution has unresolved code units.") }
        text += converted + node.templateSpans[i]!.literal.text
      }
      return { state: s, value: text }
    })
  }
  return step(widen(state, `Expression ${ts.SyntaxKind[node.kind]} is outside the JavaScript runtime model.`), unknown("Expression value is unavailable."))
}
