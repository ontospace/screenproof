import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import { Opaque } from "./model"
import type { Frame, Vm } from "./vm"
import {
  Builtin,
  Closure,
  Future,
  ListValue,
  RecordValue,
  ScriptThrow,
  Unknown,
  finiteInteger,
  isScalar,
  known,
  primitive,
  propertyIndex,
  raw,
  readsOf,
  scalar,
  string,
  truth,
  undef,
  withReads,
  type Run,
  type Value,
} from "./values"

export const standardGlobals = new Set([
  "Array",
  "Boolean",
  "Number",
  "String",
  "BigInt",
  "Object",
  "JSON",
  "Math",
  "Promise",
  "URL",
  "Error",
  "TypeError",
  "RangeError",
  "console",
  "parseInt",
  "parseFloat",
])

export class UrlValue extends RecordValue {
  constructor(readonly url: URL) {
    super("URL")
    for (const key of ["href", "origin", "pathname", "search", "hash"] as const) this.properties.set(key, scalar(url[key]))
  }
}

export const standardGet = (vm: Vm, value: Value, key: string, node: Node): Value => {
  if (value instanceof Builtin || value instanceof Closure) {
    if (key === "call" || key === "apply" || key === "bind") return new Builtin("function." + key, value)
    if (value instanceof Builtin) return new Builtin(value.name + "." + key)
  }
  if (value instanceof Future) {
    if (["then", "catch", "finally"].includes(key)) return new Builtin("promise." + key, value)
    return undef
  }
  if (value instanceof ListValue) {
    if (key === "length") return scalar(value.elements.length)
    const index = propertyIndex(key)
    if (index !== undefined && Number.isInteger(index) && index >= 0) return withReads(value.elements[index] ?? undef, readsOf(value))
    if (["push", "pop", "slice", "at", "includes", "map", "forEach", "join"].includes(key)) return new Builtin("array." + key, value)
  }
  if (value instanceof RecordValue) return withReads(value.properties.get(key) ?? undef, readsOf(value))
  if (isScalar(value)) {
    if (value.raw == null) throw new ScriptThrow(undefined, "TypeError", "Cannot read properties of null or undefined")
    if (typeof value.raw === "string") {
      if (key === "length") return scalar(value.raw.length, value.reads, value.weak)
      const i = propertyIndex(key)
      if (i !== undefined && Number.isInteger(i) && i >= 0) return scalar(value.raw[i], value.reads, value.weak)
      if (["trim", "includes", "slice", "startsWith", "endsWith", "toLowerCase", "toUpperCase"].includes(key)) return new Builtin("string." + key, value)
    }
    if (key === "toString") return new Builtin("primitive.toString", value)
    return undef
  }
  if (vm.callable(value)) return undef
  throw new Opaque(node, "Property receiver is unresolved.")
}

export const standardSet = (target: Value, key: string, value: Value, node: Node): void => {
  if (!(target instanceof RecordValue) || target.type === "namespace" || key === "__proto__")
    throw new Opaque(node, "Property assignment has unresolved receiver or prototype behavior.")
  if (target instanceof ListValue) {
    if (key === "length") throw new Opaque(node, "Array length writes require a bounded sparse array.")
    const index = propertyIndex(key)
    if (index !== undefined && Number.isInteger(index) && index >= 0 && index < 1024) {
      target.elements[index] = value
      return
    }
  }
  target.setProperty(key, value)
}

export const jsonValue = (value: unknown, sources: readonly number[] = [], depth = 0): Value => {
  if (depth > 20) return new Unknown("A JSON value reached the 20-level recursion bound.")
  if (value === null || value === undefined || typeof value === "string" || typeof value === "number" || typeof value === "boolean") return scalar(value, sources)
  if (Array.isArray(value)) return withReads(new ListValue(value.map((item: unknown) => jsonValue(item, sources, depth + 1))), sources)
  if (typeof value === "object") {
    const result = new RecordValue()
    for (const [key, field] of Object.entries(value)) result.properties.set(key, jsonValue(field, sources, depth + 1))
    return withReads(result, sources)
  }
  return new Unknown("The JSON value contains an unsupported value.")
}

const encodeJson = (value: Value, node: Node, reads: Set<number>, path: Set<RecordValue>): unknown => {
  for (const origin of readsOf(value)) reads.add(origin)
  if (isScalar(value)) {
    if (value.weak) throw new Opaque(node, "JSON serialization depends on an unresolved weak-memory read.")
    if (typeof value.raw === "bigint") throw new ScriptThrow(undefined, "TypeError", "JSON cannot serialize BigInt")
    return value.raw
  }
  if (value instanceof Closure || value instanceof Builtin) return undefined
  if (value instanceof Future) return {}
  if (!(value instanceof RecordValue) || (value.type !== "array" && value.type !== "object")) throw new Opaque(node, "JSON serialization needs an ordinary object or list.")
  if (value.properties.has("toJSON")) throw new Opaque(node, "JSON serialization can call a user toJSON hook.")
  if (path.has(value)) throw new ScriptThrow(undefined, "TypeError", "JSON cannot serialize cyclic objects")
  if (path.size >= 20) throw new Opaque(node, "JSON serialization reached the 20-level recursion bound.")
  path.add(value)
  const result =
    value instanceof ListValue
      ? value.elements.map((entry) => encodeJson(entry, node, reads, path))
      : Object.fromEntries([...value.properties].map(([key, entry]) => [key, encodeJson(entry, node, reads, path)]))
  path.delete(value)
  return result
}

const adopt = (vm: Vm, frame: Frame, promise: Future, next: Future, fn: Value, node: Node, original?: boolean): void => {
  next.dependencies = [promise]
  vm.schedule.observe(promise, (completion) => {
    vm.schedule.microtask(frame.realm, "Run promise reaction", async function* () {
      if (!vm.callable(fn) || (original !== undefined && completion.ok !== original)) {
        vm.schedule.settle(next, completion)
        return
      }
      try {
        const args = original === undefined ? [] : completion.ok ? [completion.value] : [completion.error.value]
        const value = yield* vm.invoke(fn, args, undef, node, frame)
        if (original !== undefined) vm.schedule.resolve(next, value)
        else if (value instanceof Future) {
          next.dependencies = [value]
          vm.schedule.observe(value, (after) => vm.schedule.settle(next, after.ok ? completion : after))
        } else vm.schedule.settle(next, completion)
      } catch (error) {
        if (!(error instanceof ScriptThrow)) throw error
        vm.schedule.settle(next, { ok: false, error })
      }
    })
  })
}

const promiseCall = async function* (vm: Vm, target: Builtin, args: readonly Value[], node: Node, frame: Frame, constructing: boolean): Run {
  const promise = new Future()
  const first = args[0] ?? undef
  if (target.name === "Promise" && constructing) {
    if (!vm.callable(first)) throw new ScriptThrow(undefined, "TypeError", "Promise executor is not callable")
    let called = false
    // Each executor owns a single shared first-call-wins latch.
    const resolve = new Builtin("promise.resolve-executor")
    const reject = new Builtin("promise.reject-executor")
    const settle = (value: Value, fulfilled: boolean): void => {
      if (called) return
      called = true
      if (fulfilled) vm.schedule.resolve(promise, value)
      else vm.schedule.settle(promise, { ok: false, error: new ScriptThrow(value) })
    }
    resolverEffects.set(resolve, (value) => settle(value, true))
    resolverEffects.set(reject, (value) => settle(value, false))
    try {
      yield* vm.invoke(first, [resolve, reject], undef, node, frame)
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      settle(error.value, false)
    }
    return promise
  }
  if (constructing) throw new ScriptThrow(undefined, "TypeError", "Promise method is not a constructor")
  if (target.name === "Promise.resolve") {
    if (first instanceof Future) return first
    if (first instanceof RecordValue && first.properties.has("then")) throw new Opaque(node, "Custom thenables need promise adoption semantics.")
    vm.schedule.resolve(promise, first)
    return promise
  }
  if (target.name === "Promise.reject") {
    vm.schedule.settle(promise, { ok: false, error: new ScriptThrow(first) })
    return promise
  }
  if (target.name === "Promise.all" && first instanceof ListValue) {
    const values = [...first.elements]
    const pending = values.flatMap((item) => (item instanceof Future ? [item] : []))
    promise.dependencies = pending
    if (pending.length === 0) vm.schedule.resolve(promise, new ListValue(values))
    let remaining = pending.length
    values.forEach((item, index) => {
      if (!(item instanceof Future)) return
      vm.schedule.observe(item, (completion) => {
        vm.schedule.microtask(frame.realm, "Settle Promise.all input", () => {
          if (!completion.ok) vm.schedule.settle(promise, completion)
          else {
            values[index] = completion.value
            if (--remaining === 0) vm.schedule.resolve(promise, new ListValue(values))
          }
        })
      })
    })
    return promise
  }
  const parent = target.receiver
  if (parent instanceof Future) {
    if (target.name === "promise.finally") adopt(vm, frame, parent, promise, first, node)
    else if (target.name === "promise.catch") adopt(vm, frame, parent, promise, first, node, false)
    else {
      promise.dependencies = [parent]
      vm.schedule.observe(parent, (completion) => {
        const settled = new Future()
        vm.schedule.settle(settled, completion)
        adopt(vm, frame, settled, promise, completion.ok ? first : (args[1] ?? undef), node, completion.ok)
      })
    }
    return promise
  }
  throw new Opaque(node, `Cannot project ${target.name} promise behavior.`)
}

const resolverEffects = new WeakMap<Builtin, (value: Value) => void>()
const boundFunctions = new WeakMap<Builtin, { readonly target: Value; readonly receiver: Value; readonly arguments: readonly Value[] }>()

const arrayCall = async function* (vm: Vm, target: Builtin, receiver: ListValue, args: readonly Value[], frame: Frame, node: Node): Run {
  const first = args[0] ?? undef
  const list = receiver.elements
  const method = target.name.slice("array.".length)
  if (method === "push") return scalar(list.push(...args))
  if (method === "pop") return withReads(list.pop() ?? undef, readsOf(receiver))
  if (method === "slice") return withReads(new ListValue(list.slice(Number(raw(first, node)), args[1] === undefined ? undefined : Number(raw(args[1], node)))), readsOf(receiver))
  if (method === "at") return withReads(list.at(finiteInteger(first, node)) ?? undef, readsOf(receiver))
  if (method === "includes") {
    const found = list.some((value) => (isScalar(value) && isScalar(first) ? value.raw === first.raw || Object.is(value.raw, first.raw) : value === first))
    return scalar(found, [...readsOf(receiver), ...readsOf(first)])
  }
  if (method === "join") {
    const values = list.map((item) => raw(item, node))
    return scalar(values.join(args[0] === undefined ? "," : string(first, node)), [...readsOf(receiver), ...list.flatMap(readsOf)])
  }
  const result: Value[] = []
  const size = list.length
  for (let index = 0; index < size; index += 1) {
    if (!(index in list)) continue
    result.push(yield* vm.invoke(first, [withReads(list[index]!, readsOf(receiver)), scalar(index), receiver], args[1] ?? undef, node, frame))
  }
  return method === "map" ? new ListValue(result) : undef
}

export const standardCall = async function* (vm: Vm, target: Builtin, args: readonly Value[], receiver: Value, node: Node, frame: Frame, constructing: boolean): Run {
  const name = target.name
  const first = args[0] ?? undef
  const second = args[1] ?? undef
  const resolver = resolverEffects.get(target)
  if (resolver !== undefined) {
    resolver(first)
    return undef
  }
  const bound = boundFunctions.get(target)
  if (bound !== undefined) {
    if (constructing) throw new Opaque(node, "Construction through a bound function needs constructor identity.")
    return yield* vm.invoke(bound.target, [...bound.arguments, ...args], bound.receiver, node, frame)
  }
  if (name.startsWith("function.")) {
    if (!vm.callable(receiver)) throw new ScriptThrow(undefined, "TypeError")
    if (name === "function.bind") {
      const functionValue = new Builtin("bound")
      boundFunctions.set(functionValue, { target: receiver, receiver: first, arguments: args.slice(1) })
      return functionValue
    }
    if (name === "function.apply" && !(second instanceof ListValue) && !(isScalar(second) && second.raw == null))
      throw new Opaque(node, "Function.apply requires a resolved argument array.")
    return yield* vm.invoke(receiver, name === "function.call" ? args.slice(1) : second instanceof ListValue ? second.elements : [], first, node, frame)
  }
  if (name.startsWith("Promise") || name.startsWith("promise.")) return yield* promiseCall(vm, target, args, node, frame, constructing)
  if (name === "URL") {
    if (!constructing) throw new ScriptThrow(undefined, "TypeError")
    try {
      return new UrlValue(new URL(string(first, node), args[1] === undefined ? undefined : string(second, node)))
    } catch (error) {
      if (!(error instanceof TypeError)) throw error
      throw new ScriptThrow(undefined, "TypeError", "Invalid URL")
    }
  }
  if (name === "JSON.parse") {
    if (args[1] !== undefined) throw new Opaque(node, "JSON.parse may call a user reviver.")
    try {
      return jsonValue(JSON.parse(string(first, node)), readsOf(first))
    } catch (error) {
      if (!(error instanceof SyntaxError)) throw error
      throw new ScriptThrow(undefined, "SyntaxError", error.message)
    }
  }
  if (name === "JSON.stringify") {
    if (args[1] !== undefined || args[2] !== undefined) throw new Opaque(node, "JSON.stringify uses a replacer or spacing option.")
    const reads = new Set<number>()
    const encoded = JSON.stringify(encodeJson(first, node, reads, new Set()))
    return scalar(encoded, [...reads])
  }
  if (["String", "Boolean", "Number", "BigInt", "parseInt", "parseFloat"].includes(name)) {
    if (constructing) throw new Opaque(node, "Boxed scalar constructors need object coercion semantics.")
    const input = primitive(first, node)
    try {
      switch (name) {
        case "String":
          return scalar(args.length === 0 ? "" : String(input.raw), input.reads, input.weak)
        case "Boolean":
          return scalar(Boolean(input.raw), input.reads, input.weak)
        case "Number":
          return scalar(args.length === 0 ? 0 : Number(input.raw), input.reads, input.weak)
        case "BigInt":
          return scalar(BigInt(input.raw as string | number | bigint | boolean), input.reads, input.weak)
        case "parseInt":
          return scalar(Number.parseInt(String(input.raw), args[1] === undefined ? undefined : Number(raw(second, node))), input.reads, input.weak)
        default:
          return scalar(Number.parseFloat(String(input.raw)), input.reads, input.weak)
      }
    } catch (error) {
      if (!(error instanceof Error)) throw error
      throw new ScriptThrow(undefined, error.name, error.message)
    }
  }
  if (name === "Number.isInteger" || name === "Number.isFinite" || name === "Number.isNaN" || name === "Number.isSafeInteger") {
    const input = known(first, node)
    const value = isScalar(input) ? input.raw : undefined
    const checked =
      name === "Number.isInteger"
        ? Number.isInteger(value)
        : name === "Number.isFinite"
          ? Number.isFinite(value)
          : name === "Number.isNaN"
            ? Number.isNaN(value)
            : Number.isSafeInteger(value)
    return scalar(checked, readsOf(input), isScalar(input) && input.weak)
  }
  if (name.startsWith("Math.")) {
    const values = args.map((value) => Number(raw(value, node)))
    const n = values[0] ?? NaN
    const method = name.slice(5)
    const operators = { floor: Math.floor, ceil: Math.ceil, trunc: Math.trunc, abs: Math.abs, sign: Math.sign, min: Math.min, max: Math.max }
    if (!(method in operators)) throw new Opaque(node, `Unsupported Math operation ${method}.`)
    const selected = operators[method as keyof typeof operators]
    return scalar(
      method === "min" ? Math.min(...values) : method === "max" ? Math.max(...values) : selected(n),
      args.flatMap(readsOf),
      args.some((v) => isScalar(v) && v.weak)
    )
  }
  if (["Error", "TypeError", "RangeError"].includes(name)) return new ScriptThrow(undefined, name, args[0] === undefined ? "" : string(first, node)).value
  if (name === "Array.isArray") return scalar(first instanceof ListValue)
  if (name === "Array.of") return new ListValue([...args])
  if (name === "Object.is") {
    known(first, node)
    known(second, node)
    return scalar(
      isScalar(first) && isScalar(second) ? Object.is(first.raw, second.raw) : first === second,
      [...readsOf(first), ...readsOf(second)],
      (isScalar(first) && first.weak) || (isScalar(second) && second.weak)
    )
  }
  if (name === "Object.keys" && first instanceof RecordValue) return new ListValue([...first.properties.keys()].map((key) => scalar(key)))
  if (name.startsWith("array.") && receiver instanceof ListValue) return yield* arrayCall(vm, target, receiver, args, frame, node)
  if (name === "primitive.toString" && isScalar(receiver)) {
    const arg = receiver.raw
    return scalar(
      typeof arg === "number" || typeof arg === "bigint" ? arg.toString(args[0] === undefined ? undefined : Number(raw(first, node))) : String(arg),
      receiver.reads,
      receiver.weak
    )
  }
  if (name.startsWith("string.") && isScalar(receiver) && typeof receiver.raw === "string") {
    const text = receiver.raw
    const method = name.slice(7)
    let output: string | boolean
    if (method === "trim") output = text.trim()
    else if (method === "toLowerCase") output = text.toLowerCase()
    else if (method === "toUpperCase") output = text.toUpperCase()
    else if (method === "slice") output = text.slice(Number(raw(first, node)), args[1] === undefined ? undefined : Number(raw(second, node)))
    else if (method === "startsWith") output = text.startsWith(string(first, node), args[1] === undefined ? undefined : Number(raw(second, node)))
    else if (method === "endsWith") output = text.endsWith(string(first, node), args[1] === undefined ? undefined : Number(raw(second, node)))
    else output = text.includes(string(first, node), args[1] === undefined ? undefined : Number(raw(second, node)))
    return scalar(output, [...receiver.reads, ...args.flatMap(readsOf)], receiver.weak || args.some((value) => isScalar(value) && value.weak))
  }
  if (["console.log", "console.info", "console.debug", "console.warn", "console.error"].includes(name)) return undef
  if (name === "console.assert") {
    truth(first, node)
    return undef
  }
  throw new Opaque(node, `Call to '${name}' has no projected effects.`)
}
