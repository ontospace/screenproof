import type { Node } from "../../../lang/ts"
import { ApiValue, ObjectValue, PromiseValue, truth, type Eval, type RuntimeContext, type Value } from "./runtime-values"

export const standardCall = async function* (ctx: RuntimeContext, fn: ApiValue, args: readonly Value[], node: Node, limit: (node: Node, reason: string) => never): Eval {
  switch (fn.name) {
    case "react.useRef":
      return new ObjectValue("Ref", { current: args[0] })
    case "react.useState":
    case "react.useReducer":
      return [args[fn.name === "react.useState" ? 0 : 1], new ApiValue(`ReactState:${node.getStart()}`)]
    case "String": {
      const arg = args[0]
      if (arg === null || typeof arg !== "object") return String(arg)
      return limit(node, "Cannot lower object string coercion")
    }
    case "Promise.then":
    case "Promise.catch":
    case "Promise.finally": {
      if (!(fn.receiver instanceof PromiseValue)) return limit(node, "Cannot resolve promise chain receiver")
      const parent = fn.receiver
      return new PromiseValue(parent.wait, parent.provenance, {
        parent,
        node,
        fulfilled: fn.name === "Promise.then" ? args[0] : undefined,
        rejected: fn.name === "Promise.catch" ? args[0] : fn.name === "Promise.then" ? args[1] : undefined,
        finalizer: fn.name === "Promise.finally" ? args[0] : undefined,
      })
    }
    case "Promise.resolve":
      if (args[0] instanceof PromiseValue) return args[0]
      return new PromiseValue({ kind: "microtask", label: "fulfilled Promise", resume: () => [{ label: "resumes fulfilled Promise", value: args[0] }] })
    case "Promise.reject":
      return new PromiseValue({ kind: "microtask", label: "rejected Promise", resume: () => [{ label: "rejected Promise", value: args[0], throws: true }] })
    case "JSON.stringify":
      return "<serialized value>"
    case "console.warn":
    case "console.log":
    case "console.error":
      return undefined
    case "Array.isArray":
      return Array.isArray(args[0])
    default:
      if (fn.name.startsWith("String.")) return standardString(fn, args, node, limit)
      if (fn.name.startsWith("Array.")) return yield* standardArray(ctx, fn, args, node, limit)
      if (fn.name.startsWith("ReactState:")) return undefined
      return limit(node, `Cannot resolve effects of ${fn.name}()`)
  }
}

const standardString = function (fn: ApiValue, args: readonly Value[], node: Node, limit: (node: Node, reason: string) => never): Value {
  const text = String(fn.receiver)
  switch (fn.name) {
    case "String.trim":
      return text.trim()
    case "String.trimStart":
      return text.trimStart()
    case "String.trimEnd":
      return text.trimEnd()
    case "String.toLowerCase":
      return text.toLowerCase()
    case "String.toUpperCase":
      return text.toUpperCase()
    case "String.startsWith":
      return text.startsWith(String(args[0]))
    case "String.endsWith":
      return text.endsWith(String(args[0]))
    case "String.includes":
      return text.includes(String(args[0]))
    case "String.slice":
      return text.slice(Number(args[0]), args[1] === undefined ? undefined : Number(args[1]))
    case "String.substring":
      return text.substring(Number(args[0]), args[1] === undefined ? undefined : Number(args[1]))
    case "String.replace":
      return text.replace(String(args[0]), String(args[1]))
    case "String.replaceAll":
      return text.replaceAll(String(args[0]), String(args[1]))
    case "String.normalize":
      return args[0] === undefined ? text.normalize() : limit(node, "Cannot classify normalization form")
    default:
      return limit(node, `Cannot lower ${fn.name}`)
  }
}

const standardArray = async function* (ctx: RuntimeContext, fn: ApiValue, args: readonly Value[], node: Node, limit: (node: Node, reason: string) => never): Eval {
  if (!Array.isArray(fn.receiver)) return limit(node, "Cannot resolve array receiver")
  switch (fn.name) {
    case "Array.push":
      return fn.receiver.push(...args)
    case "Array.pop":
      return fn.receiver.pop()
    case "Array.slice":
      return fn.receiver.slice(Number(args[0]), args[1] === undefined ? undefined : Number(args[1]))
    case "Array.includes":
      return fn.receiver.includes(args[0])
    case "Array.filter":
    case "Array.map": {
      const result: Value[] = []
      for (const [i, item] of fn.receiver.entries()) {
        const value = yield* ctx.invoke(args[0], [item, i, fn.receiver], node)
        if (fn.name === "Array.map") result.push(value)
        else if (truth(value)) result.push(item)
      }
      return result
    }
    default:
      return limit(node, `Cannot lower ${fn.name}`)
  }
}
