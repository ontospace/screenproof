import { TextDecoder, TextEncoder } from "node:util"
import { posix } from "node:path"
import type { Node } from "../../../lang/ts"
import { eventPromise, invokeEmitter, targetEmitter } from "./emitter"
import { fileHandle, filesystem } from "./filesystem"
import { arrayOperation, callback, cleanNumber, constructHost, hostNamespace, pathMethods, resource, storage, stringOperation, timer } from "./host"
import { RuntimeThrow, callable, isRef, isText, textOf, type Code, type Native, type Value } from "./model"
import { pipe, pipeline, unpipe } from "./pipes"
import { invokeProcess } from "./process"
import { invokePromise, staticPromise } from "./promise-api"
import { describe } from "./runtime"
import { buffer, invokeStream, newStream, resume } from "./streams"
import { objectOption, type Vm } from "./vm"

const stringArgument = (vm: Vm, value: Value, node: Node): string => {
  if (isRef(value) || callable(value)) return vm.runtime.unsupported(node, "Unsupported object-to-string conversion.")
  return textOf(value) ?? String(value)
}

const bufferOperation = (vm: Vm, name: string, receiver: Value, args: readonly Value[], node: Node): Value => {
  const r = vm.runtime
  if (name === "isBuffer") return isRef(args[0]) && r.object(args[0]).tag === "buffer"
  if (name === "toString" && isRef(receiver) && r.object(receiver).tag === "buffer") return r.object(receiver).fields.get("text")
  if (name === "alloc") {
    const size = args[0]
    if (typeof size !== "number" || !Number.isSafeInteger(size) || size < 0 || size > 1_000_000) return r.unsupported(node, "Buffer size is outside the modeled range.")
    if (args[1] !== undefined) return r.unsupported(node, "A filled Buffer needs a modeled binary value.")
    return buffer(vm, size, "\0".repeat(size))
  }
  const text = textOf(args[0])
  if (text === undefined || (args[1] !== undefined && args[1] !== "utf8" && args[1] !== "utf-8")) return r.unsupported(node, "The Buffer operation requires a UTF-8 string.")
  if (isText(args[0]) && args[0].open) r.issue(node, "The Buffer depends on a sampled input string.")
  const encoded = new TextEncoder().encode(text)
  return name === "byteLength" ? encoded.length : buffer(vm, encoded.length, new TextDecoder().decode(encoded))
}

export const invokeHost = async function* (vm: Vm, target: Native, args: readonly Value[], receiver: Value, node: Node): Code<Value> {
  const r = vm.runtime
  const { module, name } = target
  if (module === "global") {
    if (name === "queueMicrotask") {
      r.enqueue("Microtask", callback(vm, args[0]), [], node)
      return undefined
    }
    if (name === "require") {
      const path = textOf(args[0])
      return path === undefined ? r.unsupported(node, "The required module path is not resolved.") : await vm.requireModule(path, node)
    }
    if (name === "String") return args.length === 0 ? "" : isText(args[0]) ? args[0] : stringArgument(vm, args[0], node)
    if (name === "Number") return args.length === 0 ? 0 : cleanNumber(vm, args[0], node)
    if (name === "Boolean") return r.bool(args[0])
    if (name === "Array") {
      if (args.length === 1 && typeof args[0] === "number") {
        if (!Number.isSafeInteger(args[0]) || args[0] < 0 || args[0] > 1000) return r.unsupported(node, "Array length is outside the modeled range.")
        return r.alloc("array", { items: Array<Value>(args[0]) })
      }
      return r.alloc("array", { items: [...args] })
    }
    return yield* constructHost(vm, target, args, node)
  }
  if (module === "process" && name === "nextTick") {
    r.enqueue("NextTick", callback(vm, args[0]), args.slice(1), node)
    return undefined
  }
  if (module === "timers" || module === "timers/promises") return timer(vm, target, args, node)
  if (module === "function") {
    const fn = callback(vm, receiver)
    if (name === "bind") return { kind: "bound", id: r.id(), target: fn, receiver: args[0], args: args.slice(1) }
    const passed = name === "apply" ? (args[1] == null ? [] : vm.iterable(args[1], node)) : args.slice(1)
    return yield* vm.invoke(fn, passed, args[0], node)
  }
  if (module === "events") {
    if (name === "EventEmitter") return yield* constructHost(vm, target, args, node)
    const object = targetEmitter(r, args[0], node)
    const key = textOf(args[1])
    if (key === undefined || objectOption(vm, args[2], "signal", node) !== undefined)
      return r.unsupported(node, "events.once requires a resolved event name and non-abortable waiter.")
    return yield* eventPromise(vm, object, key, node)
  }
  if (module === "emitter") {
    const object = targetEmitter(r, receiver, node)
    const result = yield* invokeEmitter(vm, object, name, args, node)
    if (r.object(object).stream !== undefined && textOf(args[0]) === "data" && ["on", "once", "addListener", "prependListener", "prependOnceListener"].includes(name))
      resume(vm, object, node)
    return result
  }
  if (module === "async_hooks") return yield* constructHost(vm, target, args, node)
  if (module === "storage") {
    if (!isRef(receiver) || r.object(receiver).tag !== "storage") return r.unsupported(node, "AsyncLocalStorage method requires its resolved instance.")
    return yield* storage(vm, name, receiver, args, node)
  }
  if (module === "resource") return yield* resource(vm, name, receiver, args, node)
  if (module === "stream" || module === "stream/promises") {
    if (name === "pipeline") return yield* pipeline(vm, args, node, module === "stream/promises")
    if (name === "from") return newStream(vm, "Readable", args[1], node, vm.iterable(args[0], node))
    if (["Readable", "Writable", "Duplex", "PassThrough", "Transform"].includes(name)) return yield* constructHost(vm, target, args, node)
    const object = targetEmitter(r, receiver, node)
    if (name === "pipe") return yield* pipe(vm, object, args, node)
    if (name === "unpipe") return yield* unpipe(vm, object, args, node)
    return yield* invokeStream(vm, object, name, args, node)
  }
  if (module === "net") {
    if (name === "Socket") return yield* constructHost(vm, target, args, node)
    const socket = newStream(vm, "Socket", undefined, node)
    return yield* invokeStream(vm, socket, "connect", args, node)
  }
  if (module === "fs" || module === "fs/promises") return filesystem(vm, module, name, args, node)
  if (module === "filehandle" && isRef(receiver)) return fileHandle(vm, receiver, name, args, node)
  if (module === "child_process") return invokeProcess(vm, name, args, node)
  if (module === "promise") return invokePromise(vm, receiver, name, args, node)
  if (module === "Promise") return staticPromise(vm, name, args, node)
  if (module === "array" && isRef(receiver)) return yield* arrayOperation(vm, receiver, name, args, node)
  if (module === "string") return stringOperation(vm, receiver, target, args, node)
  if (module === "buffer") return bufferOperation(vm, name, receiver, args, node)
  if (module === "console") {
    r.record(node, name, { arguments: args.map(describe) })
    return undefined
  }
  if (module === "Array" && name === "isArray") return isRef(args[0]) && r.object(args[0]).items !== undefined
  if (module === "Number") return Number[name as "isFinite" | "isNaN" | "isInteger" | "isSafeInteger"](args[0])
  if (module === "Math")
    return (Math[name as "floor" | "ceil" | "max" | "min" | "trunc" | "abs"] as (...values: number[]) => number)(...args.map((arg) => cleanNumber(vm, arg, node)))
  if (module === "path" && pathMethods.has(name)) {
    const values = args.map((arg) => stringArgument(vm, arg, node))
    const one = values[0] ?? ""
    const open = args.some((item) => isText(item) && item.open)
    if (name === "isAbsolute") {
      if (open) r.issue(node, "The path branch uses a sampled string.")
      return posix.isAbsolute(one)
    }
    let result: string
    switch (name) {
      case "join":
        result = posix.join(...values)
        break
      case "resolve":
        result = posix.resolve("/screenproof-project", ...values)
        break
      case "basename":
        result = posix.basename(one, values[1])
        break
      case "dirname":
        result = posix.dirname(one)
        break
      case "extname":
        result = posix.extname(one)
        break
      default:
        result = posix.normalize(one)
    }
    return open ? { kind: "text", open, parts: [{ text: result, argument: true }] } : result
  }
  if (module === "globalThis") return hostNamespace(vm, name)
  throw new RuntimeThrow(r.error("Unsupported call to " + module + "." + name))
}
