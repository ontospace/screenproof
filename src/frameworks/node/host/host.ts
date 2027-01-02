import type { Node } from "../../../lang/ts"
import { emitter, emitterMethods } from "./emitter"
import { fsMethod } from "./filesystem"
import { RuntimeThrow, callable, isRef, isText, queueTarget, textOf, unbox, type Callable, type Code, type Native, type Ref, type Value } from "./model"
import { processMethods } from "./process"
import { describe } from "./runtime"
import { newPromise, settle } from "./scheduler"
import { newStream, streamMethods } from "./streams"
import { objectOption, type Vm } from "./vm"

const modules = new Set([
  "process",
  "events",
  "async_hooks",
  "stream",
  "stream/promises",
  "fs",
  "fs/promises",
  "child_process",
  "timers",
  "timers/promises",
  "net",
  "path",
  "path/posix",
  "buffer",
  "console",
])
export const builtinModule = (specifier: string): string | undefined => {
  const stripped = specifier.startsWith("node:") ? specifier.slice(5) : specifier
  return modules.has(stripped) ? stripped : undefined
}

const streamClasses = new Set(["Readable", "Writable", "Duplex", "PassThrough", "Transform"])
const arrayMethods = new Set(["push", "pop", "shift", "unshift", "slice", "splice", "forEach", "map", "filter", "join", "at", "includes", "indexOf"])
const stringMethods = new Set(["includes", "startsWith", "endsWith", "trim", "slice", "toString", "toLowerCase", "toUpperCase"])
const timerMethods = new Set(["setTimeout", "setImmediate", "clearTimeout", "clearImmediate", "setInterval", "clearInterval"])
export const pathMethods = new Set(["join", "resolve", "normalize", "basename", "dirname", "extname", "isAbsolute"])
const contextMethods = new Set(["run", "getStore", "enterWith", "exit", "disable"])

export const hostNamespace = (vm: Vm, module: string, cjs = false): Value => {
  const r = vm.runtime
  if (cjs && module === "events") return r.native("events", "EventEmitter")
  const cache = "module namespace:" + module
  const found = r.resources.get(cache)
  if (found !== undefined) return found
  const namespace = r.alloc("namespace", { module })
  r.resources.set(cache, namespace)
  return namespace
}

export const namespaceMember = (vm: Vm, module: string, name: string, node: Node): Value => {
  const r = vm.runtime
  if (name === "default") return hostNamespace(vm, module, true)
  if (module === "events" && ["EventEmitter", "once"].includes(name)) return r.native(module, name)
  if (module === "async_hooks" && ["AsyncLocalStorage", "AsyncResource"].includes(name)) return r.native(module, name)
  if (module === "stream" && (streamClasses.has(name) || name === "pipeline")) return r.native(module, name)
  if (module === "stream/promises" && name === "pipeline") return r.native(module, name)
  if (module === "net" && ["Socket", "connect", "createConnection"].includes(name)) return r.native(module, name)
  if ((module === "fs" || module === "fs/promises") && fsMethod(name)) return r.native(module, name)
  if (module === "fs" && name === "promises") return hostNamespace(vm, "fs/promises")
  if ((module === "fs" || module === "fs/promises") && name === "constants") return hostNamespace(vm, "fs/constants")
  if (module === "fs/constants" && ["F_OK", "R_OK", "W_OK", "X_OK"].includes(name)) return { F_OK: 0, R_OK: 4, W_OK: 2, X_OK: 1 }[name]
  if (module === "child_process" && processMethods.has(name)) return r.native(module, name)
  if ((module === "timers" || module === "timers/promises") && timerMethods.has(name)) return r.native(module, name)
  if ((module === "path" || module === "path/posix") && pathMethods.has(name)) return r.native("path", name)
  if (module === "path" && name === "posix") return hostNamespace(vm, "path/posix")
  if (module === "buffer" && name === "Buffer") return r.native("buffer", "Buffer")
  if (module === "process") {
    if (name === "nextTick") return r.native(module, name)
    if (name === "execPath") return "/usr/bin/node"
    if (name === "argv") {
      const old = r.resources.get("process argv")
      if (old !== undefined) return old
      const sample = ["two words", "sample", ""][r.choose("process.argv[2]", 3)]!
      const argv = r.alloc("array", { items: ["/usr/bin/node", "/screenproof-project/entry.js", { kind: "text", open: true, parts: [{ text: sample, argument: true }] }] })
      r.resources.set("process argv", argv)
      r.record(node, "process arguments", { index: 2, value: sample })
      return argv
    }
  }
  if (module === "console" && ["log", "error", "warn", "info", "debug"].includes(name)) return r.native(module, name)
  if (module === "Promise" && ["resolve", "reject", "all"].includes(name)) return r.native(module, name)
  if (module === "Number" && ["isFinite", "isNaN", "isInteger", "isSafeInteger"].includes(name)) return r.native(module, name)
  if (module === "Math" && ["floor", "ceil", "max", "min", "trunc", "abs"].includes(name)) return r.native(module, name)
  if (module === "Array" && name === "isArray") return r.native(module, name)
  return r.unsupported(node, "Native member " + module + "." + name + " is outside the Node host projection.")
}

export const globalValue = (vm: Vm, name: string, _node: Node): { found: boolean; value: Value } => {
  const r = vm.runtime
  if (name === "undefined") return { found: true, value: undefined }
  if (name === "NaN") return { found: true, value: Number.NaN }
  if (name === "Infinity") return { found: true, value: Infinity }
  if (["process", "console", "Math"].includes(name)) return { found: true, value: hostNamespace(vm, name) }
  if (timerMethods.has(name)) return { found: true, value: r.native("timers", name) }
  if (name === "Buffer") return { found: true, value: r.native("buffer", name) }
  if (["queueMicrotask", "require", "Promise", "Error", "TypeError", "RangeError", "String", "Number", "Boolean", "Array"].includes(name))
    return { found: true, value: r.native("global", name) }
  const value = r.resources.get("global:" + name)
  return { found: value !== undefined, value }
}

export const nativeMember = (vm: Vm, value: Value, property: string, node: Node): Value => {
  const r = vm.runtime
  if (isRef(value)) {
    const entry = r.object(value)
    if (entry.module !== undefined) return namespaceMember(vm, entry.module, property, node)
    if (entry.items !== undefined && arrayMethods.has(property)) return r.native("array", property)
    if (entry.promise !== undefined && ["then", "catch", "finally"].includes(property)) return r.native("promise", property)
    if (entry.tag === "storage" && contextMethods.has(property)) return r.native("storage", property)
    if (entry.tag === "resource" && ["bind", "runInAsyncScope", "emitDestroy"].includes(property)) return r.native("resource", property)
    if (entry.tag === "buffer" && property === "toString") return r.native("buffer", "toString")
    if (entry.tag === "filehandle" && ["readFile", "writeFile", "appendFile", "close"].includes(property)) return r.native("filehandle", property)
    if (entry.emitter !== undefined) {
      if (entry.stream !== undefined && ["pipe", "unpipe"].includes(property)) return r.native("stream", property)
      if (entry.stream !== undefined && streamMethods.has(property)) return r.native("stream", property)
      if (entry.stream !== undefined && property === "writableNeedDrain") return entry.stream.pressured && !entry.stream.ending
      if (entry.stream !== undefined && property === "writableLength") return entry.stream.buffered
      if (entry.stream !== undefined && property === "writableHighWaterMark") return entry.stream.highWaterMark
      if (entry.stream !== undefined && property === "writableEnded") return entry.stream.ending
      if (property === "destroyed") return entry.emitter.destroyed
      if (emitterMethods.has(property)) return r.native("emitter", property)
      if (property !== "then") return r.unsupported(node, "Emitter or stream property " + property + " has no modeled native behavior.")
    }
    return undefined
  }
  if (callable(value)) {
    value = queueTarget(value)
    if (value.kind === "native") {
      if (value.module === "buffer" && ["from", "alloc", "byteLength", "isBuffer"].includes(property)) return r.native("buffer", property)
      if (value.name === "AsyncResource" && property === "bind") return r.native("resource", "staticBind")
      if (value.name === "AsyncLocalStorage" && property === "bind") return r.native("resource", "staticBind")
      if (value.name === "AsyncLocalStorage" && property === "snapshot") return r.native("resource", "snapshot")
      if (value.name === "EventEmitter" && ["once", "EventEmitter"].includes(property)) return r.native("events", property)
      if (value.name === "Readable" && property === "from") return r.native("stream", "from")
      if (value.module === "global") return namespaceMember(vm, value.name, property, node)
    }
    if (["call", "apply", "bind"].includes(property)) return r.native("function", property)
  }
  if (textOf(value) !== undefined && stringMethods.has(property)) return r.native("string", property)
  return undefined
}

export const callback = (vm: Vm, value: Value): Callable => {
  if (callable(value)) return value
  throw new RuntimeThrow(vm.runtime.error("The callback is not a function"))
}

export const cleanNumber = (vm: Vm, value: Value, node: Node): number => {
  const normalized = unbox(value)
  if (normalized !== null && typeof normalized === "object") return vm.runtime.unsupported(node, "The number conversion needs object-to-primitive coercion.")
  if (isText(value) && value.open) vm.runtime.issue(node, "This numeric conversion uses a sampled string.")
  return Number(normalized)
}

const timeoutDelay = (vm: Vm, value: Value, node: Node): number => {
  const input = cleanNumber(vm, value, node)
  return Number.isNaN(input) || input < 1 || input > 2_147_483_647 ? 1 : Math.trunc(input)
}

export const timer = (vm: Vm, target: Native, args: readonly Value[], node: Node): Value => {
  const r = vm.runtime
  const name = target.name
  if (name.startsWith("clear")) {
    const handle = args[0]
    const id = isRef(handle) ? r.object(handle).fields.get("task") : handle
    if (typeof id === "number") r.cancelledTasks.add(id)
    r.record(node, "cancel timer", { task: id })
    return undefined
  }
  if (name === "setInterval") return r.unsupported(node, "Repeating timers need a recurrence and cancellation projection.")
  const immediate = name === "setImmediate"
  const promiseApi = target.module === "timers/promises"
  if (promiseApi && objectOption(vm, args[immediate ? 1 : 2], "signal", node) !== undefined) return r.unsupported(node, "Abortable timer promises need a modeled AbortSignal.")
  const phase = immediate ? "Check" : "Timers"
  const delay = immediate ? 0 : r.now + timeoutDelay(vm, args[promiseApi ? 0 : 1], node)
  if (promiseApi) {
    const promise = newPromise(r)
    const result = args[immediate ? 0 : 1]
    const resolve = r.internal("internal timer promise", [promise, result], () => {
      settle(r, promise, "resolved", result)
      return undefined
    })
    r.enqueue(phase, resolve, [], node, delay)
    return promise
  }
  const task = r.enqueue(phase, callback(vm, args[0]), args.slice(immediate ? 1 : 2), node, delay)
  const handle = r.alloc("timer")
  r.object(handle).fields.set("task", task.id)
  return handle
}

export const storage = async function* (vm: Vm, method: string, ref: Ref, args: readonly Value[], node: Node): Code<Value> {
  const r = vm.runtime
  if (method === "getStore") return r.readStore(ref, node)
  if (method === "disable") return r.unsupported(node, "Disabling AsyncLocalStorage needs context generations across active async resources.")
  const expected = r.intended
  const exit = method === "exit"
  const value = exit ? undefined : args[0]
  const prior = r.stores.has(ref.id) ? r.stores.get(ref.id) : r.object(ref).fields.get("defaultValue")
  const changes = isRef(prior) && isRef(value) ? prior.id !== value.id : !Object.is(unbox(prior), unbox(value))
  if (changes || method === "enterWith") r.stores = new Map([...r.stores, [ref.id, value]])
  r.record(node, exit ? "exit AsyncLocalStorage" : "enter AsyncLocalStorage", { storage: ref.id, store: describe(value), request: r.request })
  if (method === "enterWith") return undefined
  const intended = new Map(expected)
  intended.set(ref.id, value)
  r.intended = intended
  try {
    return yield* vm.invoke(callback(vm, args[exit ? 0 : 1]), args.slice(exit ? 1 : 2), null, node, intended)
  } finally {
    if (changes) r.stores = new Map([...r.stores, [ref.id, prior]])
    r.intended = expected
  }
}

export const resource = async function* (vm: Vm, method: string, receiver: Value, args: readonly Value[], node: Node): Code<Value> {
  const r = vm.runtime
  if (method === "snapshot") {
    const snapshot = r.stores
    return r.internal("internal AsyncLocalStorage snapshot", [...snapshot.values()], async function* (values, at) {
      const bound: Callable = { kind: "bound", id: r.id(), target: callback(vm, values[0]), receiver: undefined, args: [], context: snapshot }
      return yield* vm.invoke(bound, values.slice(1), undefined, at)
    })
  }
  if (method !== "staticBind" && (!isRef(receiver) || r.object(receiver).tag !== "resource")) return r.unsupported(node, "AsyncResource method requires a resolved async resource.")
  const captured = method === "staticBind" || !isRef(receiver) ? r.stores : r.object(receiver).capture!
  if (method === "emitDestroy") return receiver
  const fn = callback(vm, args[0])
  if (method === "bind" || method === "staticBind") {
    const thisArg = args[method === "staticBind" ? 2 : 1]
    return { kind: "bound", id: r.id(), target: fn, receiver: thisArg, args: [], context: captured, ...(thisArg === undefined ? { dynamicReceiver: true } : {}) }
  }
  const bound: Callable = { kind: "bound", id: r.id(), target: fn, receiver: args[1], args: [], context: captured }
  return yield* vm.invoke(bound, args.slice(2), undefined, node)
}

export const arrayOperation = async function* (vm: Vm, ref: Ref, method: string, args: readonly Value[], node: Node): Code<Value> {
  const r = vm.runtime
  const items = r.object(ref).items
  if (items === undefined) return r.unsupported(node, "Array operation requires a modeled array.")
  const integer = (at: number): number => Math.trunc(cleanNumber(vm, args[at], node))
  switch (method) {
    case "push":
      return items.push(...args.map((item) => r.queueValue(item, node)))
    case "pop":
      return items.pop()
    case "shift":
      return items.shift()
    case "unshift":
      return items.unshift(...args.map((item) => r.queueValue(item, node)))
    case "at":
      return items.at(integer(0))
    case "slice":
      return r.alloc("array", { items: items.slice(integer(0), args[1] === undefined ? undefined : integer(1)) })
    case "splice":
      return r.alloc("array", { items: args.length === 1 ? items.splice(integer(0)) : items.splice(integer(0), integer(1), ...args.slice(2)) })
    case "includes":
      return items.some((item) => vm.equal(item, args[0]) || (typeof item === "number" && typeof args[0] === "number" && Number.isNaN(item) && Number.isNaN(args[0])))
    case "indexOf":
      return items.findIndex((item) => vm.equal(item, args[0]))
    case "join": {
      const separator = args[0] === undefined ? "," : vm.toKey(args[0], node)
      const parts = items.flatMap((item, index) => [
        ...(index === 0 ? [] : [{ text: separator, argument: false }]),
        ...(isText(item) ? item.parts : [{ text: item == null ? "" : vm.toKey(item, node), argument: false }]),
      ])
      return { kind: "text", parts, open: items.some((item) => isText(item) && item.open) }
    }
    default: {
      const cb = callback(vm, args[0])
      const result: Value[] = []
      const count = items.length
      for (let i = 0; i < count; i++) {
        if (!(i in items)) continue
        const prior = items[i]
        const returned = yield* vm.invoke(cb, [prior, i, ref], args[1], node)
        if (method === "map") result[i] = returned
        else if (method === "filter" && r.bool(returned)) result.push(prior)
      }
      return method === "forEach" ? undefined : r.alloc("array", { items: result })
    }
  }
}

export const stringOperation = (vm: Vm, receiver: Value, target: Native, args: readonly Value[], node: Node): Value => {
  const r = vm.runtime
  const value = textOf(receiver)
  if (value === undefined) return r.unsupported(node, "The String method has no modeled string receiver.")
  if (target.name === "toString") return receiver
  const arg = textOf(args[0]) ?? String(args[0])
  const offset = args[1] === undefined ? undefined : cleanNumber(vm, args[1], node)
  const open = (isText(receiver) && receiver.open) || args.some((item) => isText(item) && item.open)
  if (open) r.issue(node, "The String method depends on a sampled string input.")
  switch (target.name) {
    case "includes":
      return value.includes(arg, offset)
    case "startsWith":
      return value.startsWith(arg, offset)
    case "endsWith":
      return value.endsWith(arg, offset)
    case "slice":
      return value.slice(cleanNumber(vm, args[0], node), offset)
    case "trim":
      return value.trim()
    case "toLowerCase":
      return value.toLowerCase()
    case "toUpperCase":
      return value.toUpperCase()
    default:
      return r.unsupported(node, "Unsupported String operation " + target.name + ".")
  }
}

export const constructHost = async function* (vm: Vm, target: Native, args: readonly Value[], node: Node): Code<Value> {
  const r = vm.runtime
  const { module, name } = target
  if (module === "events" && name === "EventEmitter") {
    return emitter(r, "EventEmitter", undefined, objectOption(vm, args[0], "captureRejections", node) === true)
  }
  if (module === "async_hooks" && name === "AsyncLocalStorage") {
    const instance = r.alloc("storage")
    r.object(instance).fields.set("defaultValue", objectOption(vm, args[0], "defaultValue", node))
    return instance
  }
  if (module === "async_hooks" && name === "AsyncResource") return r.alloc("resource", { capture: r.stores })
  if (module === "stream" && streamClasses.has(name)) return newStream(vm, name as "Readable" | "Writable" | "Duplex" | "PassThrough" | "Transform", args[0], node)
  if (module === "net" && name === "Socket") return newStream(vm, "Socket", args[0], node)
  if (module === "global" && ["Error", "TypeError", "RangeError"].includes(name)) {
    const error = r.error(args[0] === undefined ? "" : vm.toKey(args[0], node))
    r.object(error).fields.set("name", name)
    return error
  }
  if (module === "global" && name === "Promise") {
    const promise = newPromise(r)
    const finish = (pass: boolean): Callable =>
      r.internal("internal Promise executor completion", [promise], (values) => {
        settle(r, promise, pass ? "resolved" : "rejected", values[0])
        return undefined
      })
    try {
      yield* vm.invoke(callback(vm, args[0]), [finish(true), finish(false)], undefined, node)
    } catch (error) {
      if (!(error instanceof RuntimeThrow)) throw error
      settle(r, promise, "rejected", error.value)
    }
    return promise
  }
  return r.unsupported(node, "Unsupported constructor " + module + "." + name + ".")
}
