import { everyAsync, filterAsync, findAsync, forEachAsync, mapAsync, someAsync } from "../../../lang/ts/async"
import type { Node } from "../../../lang/ts"
import type { CssSite } from "../../../extract/css/syntax"
import { DomNode, Unsupported } from "./model"
import { DomEvent, Collection, Native, PendingPromise, RecordValue, expectNode, expectPrimitive, expectString, type Value } from "./values"
import { ambient, type DomVm } from "./vm"

const arrayMethods = new Set([
  "at",
  "includes",
  "indexOf",
  "lastIndexOf",
  "slice",
  "push",
  "pop",
  "shift",
  "unshift",
  "forEach",
  "some",
  "every",
  "find",
  "filter",
  "map",
  "join",
  "reverse",
])
const stringMethods = new Set(["includes", "startsWith", "endsWith", "slice", "trim", "toLowerCase", "toUpperCase", "split"])

const indexOf = (key: string): number | undefined => {
  const index = Number(key)
  return Number.isSafeInteger(index) && index >= 0 && String(index) === key ? index : undefined
}

export const standardGet = (vm: DomVm, receiver: Value, key: string, node: Node): { value: Value } | undefined => {
  if (receiver instanceof RecordValue) return { value: receiver.fields.get(key) }
  if (receiver instanceof PendingPromise && ["then", "catch", "finally"].includes(key)) return { value: new Native("promise:" + key, receiver) }
  if (Array.isArray(receiver)) {
    const origin = vm.live.arrays.get(receiver)
    if (key === "length") return { value: origin === undefined ? receiver.length : vm.live.collectionLength(origin, node) }
    const index = indexOf(key)
    if (index !== undefined) return { value: origin === undefined ? receiver[index] : vm.live.index(origin, index) }
    if (arrayMethods.has(key)) return { value: new Native("array:" + key, receiver) }
    return { value: undefined }
  }
  if (typeof receiver === "string") {
    if (key === "length") return { value: receiver.length }
    const index = indexOf(key)
    if (index !== undefined) return { value: receiver[index] }
    if (stringMethods.has(key)) return { value: new Native("string:" + key, receiver) }
  }
  if (receiver instanceof Native && receiver.op === "window" && ambient(key)) return { value: vm.global(key) }
  if (receiver instanceof Native && !receiver.op.includes(":")) {
    const allowed = {
      Array: ["from", "of", "isArray"],
      Object: ["assign", "keys", "values", "entries", "hasOwn"],
      Promise: ["resolve", "reject", "race", "all", "allSettled"],
      console: ["log", "debug", "warn", "error", "info"],
      Number: ["isFinite", "isInteger", "isNaN", "isSafeInteger"],
      Math: ["floor", "ceil", "trunc", "abs", "round", "max", "min"],
    } as Readonly<Record<string, readonly string[]>>
    if (allowed[receiver.op]?.includes(key)) return { value: new Native(receiver.op + ":" + key) }
  }
  return undefined
}

export const standardWrite = (vm: DomVm, receiver: Value, key: string, value: Value): boolean => {
  if (receiver instanceof RecordValue) {
    if (key === "__proto__") return false
    receiver.fields.set(key, value)
    return true
  }
  if (Array.isArray(receiver)) {
    const index = indexOf(key)
    if (index === undefined || index > 4096) return false
    vm.live.arrays.delete(receiver)
    receiver[index] = value
    return true
  }
  return false
}

const snapshot = (vm: DomVm, values: Value[], collection: Collection): Value[] => {
  vm.live.arrays.set(values, new Collection(collection.owner, () => values.map((item) => item as DomNode), false, "array snapshot"))
  return values
}

const array = async (vm: DomVm, list: Value[], key: string, args: readonly Value[], site: CssSite): Promise<Value> => {
  const index = (i: number) => (args[i] === undefined ? undefined : Number(expectPrimitive(args[i], site)))
  const edited = (): void => {
    if (vm.live.arrays.has(list)) vm.live.arrays.delete(list)
  }
  switch (key) {
    case "at":
      return list.at(index(0) ?? 0)
    case "includes":
      return list.includes(args[0], index(1))
    case "indexOf":
      return list.indexOf(args[0], index(1))
    case "lastIndexOf":
      return index(1) === undefined ? list.lastIndexOf(args[0]) : list.lastIndexOf(args[0], index(1))
    case "slice": {
      const result = list.slice(index(0), index(1))
      const origin = vm.live.arrays.get(list)
      return origin === undefined ? result : snapshot(vm, result, origin)
    }
    case "push":
      edited()
      return list.push(...args)
    case "pop":
      edited()
      return list.pop()
    case "shift":
      edited()
      return list.shift()
    case "unshift":
      edited()
      return list.unshift(...args)
    case "reverse":
      edited()
      return list.reverse()
    case "join":
      return list.map((item) => (item == null ? "" : expectString(item, site))).join(args[0] === undefined ? "," : expectString(args[0], site))
    case "forEach":
      await forEachAsync(list, async (item, i) => await vm.invoke(args[0], [item, i, list], site))
      return undefined
    case "some":
      return await someAsync(list, async (item, i) => Boolean(await vm.invoke(args[0], [item, i, list], site)))
    case "every":
      return await everyAsync(list, async (item, i) => Boolean(await vm.invoke(args[0], [item, i, list], site)))
    case "find":
      return await findAsync(list, async (item, i) => Boolean(await vm.invoke(args[0], [item, i, list], site)))
    case "filter":
      return await filterAsync(list, async (item, i) => Boolean(await vm.invoke(args[0], [item, i, list], site)))
    case "map":
      return await mapAsync(list, async (item, i) => await vm.invoke(args[0], [item, i, list], site))
    default:
      throw new Unsupported(site, `Array operation '${key}' is not modeled.`)
  }
}

const chain = async (vm: DomVm, source: PendingPromise, kind: string, args: readonly Value[], site: CssSite): Promise<PendingPromise> => {
  const next = new PendingPromise(site)
  next.dependencies.add(source)
  for (const event of source.eventTypes) next.eventTypes.add(event)
  await vm.schedule.notify(source, async (settled) => {
    const failed = settled.status === "rejected"
    const callback = kind === "finally" ? args[0] : kind === "catch" ? (failed ? args[0] : undefined) : args[Number(failed)]
    if (callback == null) {
      await vm.schedule.resolve(next, settled.value, failed)
      return
    }
    try {
      const result = await vm.invoke(callback, kind === "finally" ? [] : [settled.value], site)
      if (kind === "finally") {
        await vm.schedule.notify(
          await vm.asPromise(result, site),
          async (cleanup) => await vm.schedule.resolve(next, cleanup.status === "rejected" ? cleanup.value : settled.value, cleanup.status === "rejected" || failed)
        )
      } else await vm.schedule.resolve(next, result)
    } catch (error) {
      await vm.schedule.catchPromise(next, error)
    }
  })
  return next
}

const promise = async (vm: DomVm, op: string, args: readonly Value[], site: CssSite): Promise<PendingPromise> => {
  if (op === "resolve") return await vm.asPromise(args[0], site)
  const result = new PendingPromise(site)
  if (op === "reject") {
    await vm.schedule.resolve(result, args[0], true)
    return result
  }
  const values = vm.iterable(args[0], site)
  const promises = await mapAsync(values, async (item) => await vm.asPromise(item, site))
  for (const item of promises) result.dependencies.add(item)
  if (promises.length === 0 && op !== "race") await vm.schedule.resolve(result, [])
  let pending = promises.length
  const settledValues: Value[] = []
  for (const [i, item] of promises.entries()) {
    await vm.schedule.notify(item, async (settled) => {
      const failed = settled.status === "rejected"
      if (op === "race" || (op === "all" && failed)) {
        await vm.schedule.resolve(result, settled.value, failed)
        return
      }
      settledValues[i] =
        op === "all"
          ? settled.value
          : new RecordValue(
              new Map<string, Value>([
                ["status", settled.status],
                [failed ? "reason" : "value", settled.value],
              ])
            )
      pending -= 1
      if (pending === 0) await vm.schedule.resolve(result, settledValues)
    })
  }
  return result
}

export const standardCall = async (vm: DomVm, callable: Native, args: readonly Value[], site: CssSite): Promise<Value> => {
  const [kind, member] = callable.op.split(":")
  if (kind === "promise" && callable.owner instanceof PendingPromise) return await chain(vm, callable.owner, member!, args, site)
  if (kind === "Promise" && member !== undefined) return await promise(vm, member, args, site)
  if (kind === "console") return undefined
  if (kind === "array" && Array.isArray(callable.owner)) return await array(vm, callable.owner, member!, args, site)
  if (kind === "string" && typeof callable.owner === "string") {
    const text = callable.owner
    const first = () => expectString(args[0], site)
    const index = (arg: number) => (args[arg] === undefined ? undefined : Number(expectPrimitive(args[arg], site)))
    switch (member) {
      case "includes":
        return text.includes(first(), index(1))
      case "startsWith":
        return text.startsWith(first(), index(1))
      case "endsWith":
        return text.endsWith(first(), index(1))
      case "slice":
        return text.slice(index(0), index(1))
      case "trim":
        return text.trim()
      case "toLowerCase":
        return text.toLowerCase()
      case "toUpperCase":
        return text.toUpperCase()
      case "split":
        return args[0] === undefined ? [text] : text.split(first(), index(1))
    }
  }
  if (kind === "Array") {
    if (member === "isArray") return Array.isArray(args[0])
    if (member === "of") return [...args]
    if (member === "from") {
      const input = args[0]
      const items = vm.iterable(input, site)
      if (args[1] !== undefined) return await mapAsync(items, async (item, i) => await vm.invoke(args[1], [item, i], site))
      return input instanceof Collection ? snapshot(vm, items, input) : items
    }
  }
  if (kind === "Object") {
    const first = args[0]
    if (!(first instanceof RecordValue)) throw new Unsupported(site, "Object operations require ordinary modeled own properties.")
    if (member === "keys") return [...first.fields.keys()]
    if (member === "values") return [...first.fields.values()]
    if (member === "entries") return [...first.fields].map(([key, value]) => [key, value])
    if (member === "hasOwn") return first.fields.has(expectString(args[1], site))
    if (member === "assign") {
      for (const next of args.slice(1)) {
        if (next == null) continue
        if (!(next instanceof RecordValue) || next.fields.has("__proto__")) throw new Unsupported(site, "Object.assign source has unresolved property effects.")
        for (const [key, value] of next.fields) first.fields.set(key, value)
      }
      return first
    }
  }
  if (kind === "Number") {
    if (member === "isFinite") return Number.isFinite(args[0])
    if (member === "isNaN") return Number.isNaN(args[0])
    if (member === "isInteger") return Number.isInteger(args[0])
    if (member === "isSafeInteger") return Number.isSafeInteger(args[0])
    return args.length === 0 ? 0 : Number(expectPrimitive(args[0], site))
  }
  if (kind === "parseFloat") return Number.parseFloat(expectString(args[0], site))
  if (kind === "parseInt") return Number.parseInt(expectString(args[0], site), args[1] === undefined ? undefined : Number(expectPrimitive(args[1], site)))
  if (kind === "Boolean") return Boolean(args[0])
  if (kind === "String") return args.length === 0 ? "" : expectString(args[0], site)
  if (kind === "Math") {
    const values = args.map((item) => Number(expectPrimitive(item, site)))
    const [first = NaN] = values
    switch (member) {
      case "floor":
        return Math.floor(first)
      case "ceil":
        return Math.ceil(first)
      case "trunc":
        return Math.trunc(first)
      case "abs":
        return Math.abs(first)
      case "round":
        return Math.round(first)
      case "max":
        return Math.max(...values)
      case "min":
        return Math.min(...values)
    }
  }
  if (kind === "setTimeout") return vm.schedule.setTimer("timer", args[0], expectPrimitive(args[1], site), args.slice(2), site)
  if (kind === "requestAnimationFrame") return vm.schedule.setTimer("frame", args[0], 0, [], site)
  if (kind === "clearTimeout" || kind === "cancelAnimationFrame") {
    vm.schedule.clear(args[0])
    return undefined
  }
  if (kind === "queueMicrotask") {
    await vm.schedule.microtask(async () => await vm.invoke(args[0], [], site))
    return undefined
  }
  if (kind === "getComputedStyle") {
    if (args[1] != null && args[1] !== "") throw new Unsupported(site, "Pseudo-element computed style needs a generated box model.")
    vm.schedule.flush()
    return new Native("view:computed", expectNode(args[0], site))
  }
  if (kind === "matchMedia") {
    const source = expectString(args[0], site)
    const query = source.toLowerCase().replaceAll(/\s/g, "")
    const parsed = /^\(prefers-reduced-motion(?::(reduce|no-preference))?\)$/.exec(query)
    if (parsed === null) throw new Unsupported(site, `Media query '${source}' is outside this script environment model.`)
    return new RecordValue(
      new Map<string, Value>([
        ["media", source],
        ["matches", vm.tree.environment.reducedMotion === (parsed[1] ?? "reduce")],
      ])
    )
  }
  throw new Unsupported(site, `Call to '${callable.op}' is outside the DOM model.`)
}

export const standardNew = async (vm: DomVm, callable: Value, args: readonly Value[], site: CssSite): Promise<Value> => {
  if (!(callable instanceof Native)) throw new Unsupported(site, "A user constructor needs object allocation and prototype semantics.")
  if (callable.op === "Promise") {
    const result = new PendingPromise(site)
    vm.schedule.constructing.push(result)
    try {
      const resolve = new Native("resolve", undefined, async ([value]) => {
        await vm.schedule.resolve(result, value)
        return undefined
      })
      const reject = new Native("reject", undefined, async ([value]) => {
        await vm.schedule.resolve(result, value, true)
        return undefined
      })
      vm.schedule.promiseCallbacks.set(resolve, result)
      vm.schedule.promiseCallbacks.set(reject, result)
      await vm.invoke(args[0], [resolve, reject], site)
    } catch (error) {
      await vm.schedule.catchPromise(result, error)
    } finally {
      vm.schedule.constructing.pop()
    }
    return result
  }
  if (["Event", "MouseEvent", "PointerEvent", "CustomEvent", "TransitionEvent", "AnimationEvent"].includes(callable.op)) {
    const fields = args[1] instanceof RecordValue ? args[1].fields : new Map<string, Value>()
    return new DomEvent(
      expectString(args[0], site),
      vm.tree.document,
      Boolean(fields.get("bubbles")),
      Boolean(fields.get("composed")),
      Boolean(fields.get("cancelable")),
      new Map(fields)
    )
  }
  if (callable.op === "TypeError" || callable.op === "Error")
    return new RecordValue(
      new Map<string, Value>([
        ["name", callable.op],
        ["message", expectString(args[0], site)],
      ])
    )
  throw new Unsupported(site, `Constructor '${callable.op}' is outside the DOM model.`)
}
