import { everyAsync, forEachAsync, mapAsync, someAsync } from "../../../lang/ts/async"
import { URLSearchParams } from "node:url"
import type { Node } from "../../../lang/ts"
import { Boundary } from "./model"
import { isCallable, type VM } from "./vm"
import { BrowserPromise, JavaScriptThrow, Native, ParsedURL, RecordValue, asPrimitive, isPrimitive, type Value } from "./values"

export class SetValue extends RecordValue {
  readonly entries: Set<Value>
  constructor(values: readonly Value[]) {
    super("Set")
    this.entries = new Set(values)
  }
}

export class ParamsValue extends RecordValue {
  private readonly changes = new Map<string, Value>()
  constructor(
    readonly data: URLSearchParams,
    readonly first?: (key: string) => Value
  ) {
    super("URLSearchParams")
  }

  get(key: string): Value {
    if (this.changes.has(key)) return this.changes.get(key)
    return this.first === undefined ? this.data.get(key) : this.first(key)
  }

  change(key: string, op: "set" | "append" | "delete", next: string): void {
    const prior = this.first === undefined ? undefined : this.get(key)
    if (op === "delete") this.data.delete(key)
    else this.data[op](key, next)
    if (this.first !== undefined) this.changes.set(key, op === "delete" ? null : op === "append" && prior !== null ? prior : next)
  }

  clone(): ParamsValue {
    const next = new ParamsValue(new URLSearchParams(this.data), this.first)
    for (const [key, value] of this.changes) next.changes.set(key, value)
    return next
  }
}

const callArray = async (vm: VM, key: string, receiver: Value[], args: readonly Value[], node: Node): Promise<Value> => {
  switch (key) {
    case "includes":
    case "indexOf": {
      const from = Math.trunc(Number(asPrimitive(args[1], node)) || 0)
      const start = from < 0 ? Math.max(receiver.length + from, 0) : from
      for (let index = start; index < receiver.length; index += 1) {
        const value = receiver[index]
        if (key === "indexOf" && !(index in receiver)) continue
        if (vm.equal(value, args[0], node) || (key === "includes" && Number.isNaN(value) && Number.isNaN(args[0]))) return key === "includes" ? true : index
      }
      return key === "includes" ? false : -1
    }
    case "at":
      return receiver.at(Number(asPrimitive(args[0], node)))
    case "slice":
      return receiver.slice(Number(asPrimitive(args[0], node)), args[1] === undefined ? undefined : Number(asPrimitive(args[1], node)))
    case "push":
      return receiver.push(...args)
    case "pop":
      return receiver.pop()
    case "shift":
      return receiver.shift()
    case "unshift":
      return receiver.unshift(...args)
    case "every":
      return await everyAsync(receiver, async (item, index) => vm.truth(await vm.invoke(args[0], [item, index, receiver], node), node))
    case "some":
      return await someAsync(receiver, async (item, index) => vm.truth(await vm.invoke(args[0], [item, index, receiver], node), node))
    case "map":
      return await mapAsync(receiver, async (item, index) => await vm.invoke(args[0], [item, index, receiver], node))
    case "forEach":
      await forEachAsync(receiver, async (item, index) => await vm.invoke(args[0], [item, index, receiver], node))
      return undefined
    case "join":
      return receiver.map((item) => asPrimitive(item, node)).join(args[0] === undefined ? undefined : String(asPrimitive(args[0], node)))
    default:
      throw new Boundary(`Array method '${key}' is outside the browser projection.`, node)
  }
}

const arrayFunctions = new Set(["includes", "indexOf", "at", "slice", "push", "pop", "shift", "unshift", "every", "some", "map", "forEach", "join"])
const stringFunctions = new Set(["startsWith", "endsWith", "includes", "slice", "substring", "at", "charAt", "indexOf", "trim", "toLowerCase", "toUpperCase", "toString", "split"])
const callString = (key: string, receiver: string, args: readonly Value[], node: Node): Value => {
  const first = asPrimitive(args[0], node)
  const second = args[1] === undefined ? undefined : Number(asPrimitive(args[1], node))
  switch (key) {
    case "startsWith":
      return receiver.startsWith(String(first), second)
    case "endsWith":
      return receiver.endsWith(String(first), second)
    case "includes":
      return receiver.includes(String(first), second)
    case "slice":
      return receiver.slice(Number(first), second)
    case "substring":
      return receiver.substring(Number(first), second)
    case "at":
      return receiver.at(Number(first))
    case "charAt":
      return receiver.charAt(Number(first))
    case "indexOf":
      return receiver.indexOf(String(first), second)
    case "trim":
      return receiver.trim()
    case "toLowerCase":
      return receiver.toLowerCase()
    case "toUpperCase":
      return receiver.toUpperCase()
    case "toString":
      return receiver
    case "split":
      return first === undefined ? [receiver] : receiver.split(String(first), second)
    default:
      throw new Boundary(`String method '${key}' is outside the browser projection.`, node)
  }
}

export const resolvePromiseMethod = (vm: VM, key: string, incoming: BrowserPromise, args: readonly Value[], site: Node): BrowserPromise => {
  const result = new BrowserPromise()
  const s = vm.schedule
  s.wait(incoming, `Promise.${key}`, async () => {
    const rejected = incoming.state === "rejected"
    const handler = key === "then" ? args[rejected ? 1 : 0] : key === "catch" && !rejected ? undefined : args[0]
    if (!isCallable(handler)) {
      s.settle(result, incoming.value, rejected)
      return
    }
    try {
      const output = await vm.invoke(handler, key === "finally" ? [] : [incoming.value], site)
      if (key !== "finally") {
        s.settle(result, output)
        return
      }
      const after = s.fulfilled(output)
      s.wait(after, "finally completion", async () => s.settle(result, after.state === "rejected" ? after.value : incoming.value, rejected || after.state === "rejected"))
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      s.settle(result, error.value, true)
    }
  })
  return result
}

export const ordinaryMember = (vm: VM, receiver: Value, key: string, node: Node): { readonly value: Value } | undefined => {
  if (receiver instanceof Native || (receiver !== null && typeof receiver === "object" && "lexicalThis" in receiver)) {
    if (key === "bind")
      return {
        value: new Native("Function.bind", async (args, _site, self) => {
          if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
          return new Native("bound function", async (later, site) => await vm.invoke(receiver, [...args.slice(1), ...later], site, args[0]))
        }),
      }
    if (key === "call" || key === "apply")
      return {
        value: new Native(`Function.${key}`, async (args, site, self) => {
          if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
          const input = key === "call" ? args.slice(1) : args[1]
          if (input !== undefined && input !== null && !Array.isArray(input)) throw new Boundary("Function.apply needs an array argument.", site)
          return await vm.invoke(receiver, input ?? [], site, args[0])
        }),
      }
  }
  if (receiver instanceof BrowserPromise && (key === "then" || key === "catch" || key === "finally")) {
    return {
      value: new Native(`Promise.${key}`, async (args, site, self) => {
        if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
        return resolvePromiseMethod(vm, key, receiver, args, site)
      }),
    }
  }
  if (receiver instanceof SetValue && key === "size") return { value: receiver.entries.size }
  if (receiver instanceof SetValue && (key === "add" || key === "delete" || key === "has")) {
    return {
      value: new Native(`Set.${key}`, async ([value], site, self) => {
        if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
        if (key === "has") return [...receiver.entries].some((entry) => vm.equal(entry, value, site) || (Number.isNaN(entry) && Number.isNaN(value)))
        if (key === "delete") return receiver.entries.delete(value)
        receiver.entries.add(value)
        return receiver
      }),
    }
  }
  if (receiver instanceof ParamsValue && (key === "get" || key === "has" || key === "set" || key === "delete" || key === "append" || key === "toString")) {
    return {
      value: new Native(`URLSearchParams.${key}`, async (args, site, self) => {
        if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
        const name = String(asPrimitive(args[0], site))
        if (key === "get") return receiver.get(name)
        if (key === "has") return receiver.get(name) !== null
        if (key === "toString") {
          if (receiver.first !== undefined) throw new Boundary("Serializing a projected query needs its complete key set.", site)
          return receiver.data.toString()
        }
        receiver.change(name, key, String(asPrimitive(args[1], site)))
        return undefined
      }),
    }
  }
  if (typeof receiver === "string" && stringFunctions.has(key))
    return {
      value: new Native(`String.${key}`, async (args, site, self) => {
        if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
        return callString(key, receiver, args, site)
      }),
    }
  if (Array.isArray(receiver) && arrayFunctions.has(key))
    return {
      value: new Native(`Array.${key}`, async (args, site, self) => {
        if (self !== receiver) throw new JavaScriptThrow(undefined, "TypeError")
        return await callArray(vm, key, receiver, args, site)
      }),
    }
  if (Array.isArray(receiver) || typeof receiver === "string") {
    if (key === "length") return { value: receiver.length }
    const index = Number(key)
    if (Number.isSafeInteger(index) && index >= 0 && String(index) === key) return { value: receiver[index] }
  }
  if (receiver instanceof RecordValue && receiver.fields.has(key)) return { value: receiver.fields.get(key) }
  if (typeof receiver === "bigint" || typeof receiver === "number" || typeof receiver === "boolean") {
    if (key === "toString") return { value: new Native("primitive.toString", async (_args, _site, self) => String(self)) }
  }
  if (receiver instanceof ParsedURL && receiver.url === undefined && key === "searchParams")
    throw new Boundary("Query fields of an unbounded parsed URL are outside the origin and protocol projection.", node)
  return undefined
}

export const jsonValue = (value: Value, site: Node, stack = new Set<Value>()): unknown => {
  if (isPrimitive(value)) return value
  if (value instanceof Native || (typeof value === "object" && value !== null && "lexicalThis" in value)) return undefined
  if (stack.has(value)) throw new JavaScriptThrow(undefined, "TypeError")
  stack.add(value)
  try {
    if (value instanceof ParsedURL && value.url) return value.url.href
    if (Array.isArray(value)) return value.map((item) => jsonValue(item, site, stack))
    if (value instanceof RecordValue && value.type === "Object" && !value.fields.has("toJSON"))
      return Object.fromEntries([...value.fields].map(([key, item]) => [key, jsonValue(item, site, stack)]))
    throw new Boundary("JSON value conversion is outside the modeled input.", site)
  } finally {
    stack.delete(value)
  }
}
