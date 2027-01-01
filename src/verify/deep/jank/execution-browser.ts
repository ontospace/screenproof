import type { TsNode } from "../../ast-utils"
import { emit, fresh, isKind, isReference, issue, putProperty, unknown, type ExecutionContext, type Reference, type State, type Value } from "./execution-values"

const GLOBAL_APIS = new Set([
  "requestAnimationFrame",
  "cancelAnimationFrame",
  "setTimeout",
  "clearTimeout",
  "setInterval",
  "clearInterval",
  "queueMicrotask",
  "getComputedStyle",
  "matchMedia",
  "alert",
  "confirm",
  "prompt",
  "fetch",
  "useLayoutEffect",
  "useEffect",
  "useState",
  "useRef",
  "useReducer",
  "AbortController",
  "XMLHttpRequest",
])
const GLOBAL_OBJECTS = new Map<string, Reference["kind"]>([
  ["window", "dom"],
  ["document", "dom"],
  ["JSON", "external"],
  ["console", "external"],
  ["navigator", "external"],
  ["localStorage", "external"],
  ["sessionStorage", "external"],
  ["React", "external"],
])
export const ITERATORS = new Set(["map", "flatMap", "forEach", "filter", "reduce", "some", "every", "find", "findIndex"])
const DOM_METHODS = new Set([
  "addEventListener",
  "removeEventListener",
  "dispatchEvent",
  "getBoundingClientRect",
  "getClientRects",
  "animate",
  "querySelector",
  "querySelectorAll",
  "getElementById",
  "getElementsByClassName",
  "getElementsByTagName",
  "createElement",
  "appendChild",
  "insertBefore",
  "removeChild",
  "replaceChild",
  "append",
  "prepend",
  "replaceChildren",
  "remove",
  "setAttribute",
  "removeAttribute",
  "toggleAttribute",
  "hasAttribute",
  "getAttribute",
])
const CELL = /^(?:0|[1-9]\d*)$/

export const browserGlobal = (name: string): Value => {
  if (name === "undefined") return undefined
  if (name === "NaN") return NaN
  if (name === "Infinity") return Infinity
  if (name === "globalThis" || name === "self") return { kind: "dom", id: "window" }
  if (GLOBAL_APIS.has(name)) return { kind: "builtin", api: name }
  const kind = GLOBAL_OBJECTS.get(name)
  return kind === undefined ? { kind: "external", id: `global ${name}` } : { kind, id: name }
}

const method = (api: string, receiver: Reference): Value => ({ kind: "builtin", api, receiver })

export const readProperty = (ctx: ExecutionContext, state: State, node: TsNode, value: Value, key: string, observe = true): Value => {
  if (value === undefined || value === null) {
    state.completion = "throw"
    state.value = unknown(fresh(ctx, "TypeError"))
    return undefined
  }
  if (typeof value === "string") {
    if (key === "length") return value.length
    if (CELL.test(key)) return value[Number(key)]
  }
  if (!isReference(value)) {
    if (isKind(value, "function") && (key === "bind" || key === "call" || key === "apply")) return { kind: "builtin", api: `Function.${key}` }
    return unknown(`property ${key}`, "any", false, true)
  }
  if (observe) emit(state, node, { kind: "read", receiver: value, key })
  const props = state.heap.get(value.id)
  if (props?.has(key)) return props.get(key)
  if (value.kind === "object") return undefined
  if (value.kind === "array") {
    if (key === "length") {
      if (value.boundedArray) state.cardinality = ctx.observedCardinality = true
      return value.length
    }
    if (ITERATORS.has(key) || key === "push" || key === "values" || key === "entries" || key === "keys") return method(`array.${key}`, value)
    if (CELL.test(key) && Number(key) < (value.length ?? 0)) {
      const id = `${value.id}[${key}]`
      return { kind: value.itemKind ?? "external", id }
    }
    return undefined
  }
  if (value.id === "window") {
    if (key === "window" || key === "self" || key === "top") return value
    if (key === "visualViewport") return { kind: "dom", id: "visualViewport" }
    if (GLOBAL_APIS.has(key)) return method(key, value)
    if (GLOBAL_OBJECTS.has(key)) return browserGlobal(key)
  }
  if (value.id === "JSON" && (key === "parse" || key === "stringify")) return method(`JSON.${key}`, value)
  if ((value.id === "localStorage" || value.id === "sessionStorage") && ["getItem", "setItem", "removeItem", "clear", "key"].includes(key))
    return method(`${value.id}.${key}`, value)
  if (value.id === "React" && ["useLayoutEffect", "useEffect", "useState", "useReducer", "useRef"].includes(key)) return method(key, value)
  if (value.id === "navigator" && key === "getGamepads") return method("navigator.getGamepads", value)
  if (value.id === "console") return method(`console.${key}`, value)
  if (value.kind === "event") {
    if (key === "preventDefault" || key === "stopPropagation" || key === "stopImmediatePropagation") return method(`event.${key}`, value)
    if (key === "cancelable") return true
  }
  if (value.kind === "dom" && (key === "body" || key === "documentElement") && value.id === "document") return { kind: "dom", id: `document.${key}` }
  if (value.kind === "controller") {
    if (key === "abort") return method("controller.abort", value)
    if (key === "signal") return { kind: "signal", id: `${value.id}.signal` }
  }
  if (value.kind === "signal" && key === "aborted") return false
  if (value.kind === "xhr" && (key === "open" || key === "send")) return method(`xhr.${key}`, value)
  if (value.kind === "style") {
    if (key === "setProperty" || key === "removeProperty") return method(`style.${key}`, value)
    return ""
  }
  if (value.kind === "classList" && (key === "add" || key === "remove" || key === "toggle" || key === "replace")) return method(`classList.${key}`, value)
  if (value.kind === "dom" || value.kind === "external") {
    if (DOM_METHODS.has(key)) return method(`dom.${key}`, value)
    if (key === "style" || key === "classList") return { kind: key, id: `${value.id}.${key}` }
  }
  if (value.kind === "external" && ITERATORS.has(key)) return method(`array.${key}`, { ...value, kind: "array", length: ctx.itemCount, boundedArray: true })
  if (value.kind === "external" && key === "length") {
    state.cardinality = ctx.observedCardinality = true
    return ctx.itemCount
  }
  if (value.kind === "external" && CELL.test(key)) return { kind: "external", id: `${value.id}[${key}]` }
  const iterationDependent = value.id.includes("[")
  return unknown(`${value.id}.${key}`, "any", iterationDependent, value.kind === "data")
}

export const writeProperty = (state: State, node: TsNode, receiver: Reference, key: string, value: Value): void => {
  const prior = state.heap.get(receiver.id)?.get(key)
  emit(state, node, { kind: "write", receiver, key, value, prior })
  putProperty(state, receiver, key, value)
}

const array = (ctx: ExecutionContext, label: string, length: number, itemKind?: Reference["kind"], boundedArray = false): Reference => ({
  kind: "array",
  id: fresh(ctx, label),
  length,
  ...(itemKind === undefined ? {} : { itemKind }),
  boundedArray,
})

export const allocateArray = (ctx: ExecutionContext, state: State, values: readonly Value[]): Reference => {
  const result = array(ctx, "array", values.length)
  values.forEach((value, index) => putProperty(state, result, String(index), value))
  return result
}

export const executeBuiltin = (ctx: ExecutionContext, state: State, node: TsNode, callee: Extract<Value, { kind: "builtin" }>, args: readonly Value[]): Value => {
  const { api, receiver } = callee
  let result: Value
  switch (api) {
    case "requestAnimationFrame":
    case "setInterval":
    case "setTimeout":
      result = { kind: "object", id: fresh(ctx, api) }
      break
    case "dom.querySelectorAll":
    case "dom.getElementsByClassName":
    case "dom.getElementsByTagName":
      result = array(ctx, api, ctx.itemCount, "dom", true)
      break
    case "dom.getBoundingClientRect":
      result = { kind: "data", id: fresh(ctx, api) }
      break
    case "dom.getClientRects":
      result = array(ctx, api, ctx.itemCount, "data", true)
      break
    case "dom.createElement":
    case "dom.querySelector":
    case "dom.getElementById":
      result = { kind: "dom", id: fresh(ctx, api) }
      break
    case "JSON.parse":
      result = { kind: "data", id: fresh(ctx, api) }
      break
    case "AbortController":
      result = { kind: "controller", id: fresh(ctx, api) }
      break
    case "controller.abort":
      if (receiver) putProperty(state, { kind: "signal", id: `${receiver.id}.signal` }, "aborted", true)
      break
    case "XMLHttpRequest":
      result = { kind: "xhr", id: fresh(ctx, api) }
      break
    case "xhr.open":
      if (receiver) putProperty(state, receiver, "async", args.length < 3 || Boolean(args[2]))
      break
    case "useRef": {
      const ref: Reference = { kind: "react-ref", id: fresh(ctx, api) }
      putProperty(state, ref, "current", args[0])
      result = ref
      break
    }
    case "useState":
    case "useReducer":
      result = allocateArray(ctx, state, [args[0], { kind: "builtin", api: "React.dispatch" }])
      break
    case "navigator.getGamepads":
      result = array(ctx, api, 4, "data")
      break
    case "array.push":
      if (!receiver) break
      {
        const length = Number(state.heap.get(receiver.id)?.get("length") ?? receiver.length ?? 0)
        args.forEach((arg, i) => putProperty(state, receiver, String(length + i), arg))
        putProperty(state, receiver, "length", length + args.length)
        result = length + args.length
      }
      break
    default:
      if (api.startsWith("localStorage.") || api.startsWith("sessionStorage.")) result = unknown(fresh(ctx, api), "any", false, false)
      else if (api === "getComputedStyle") result = { kind: "style", id: fresh(ctx, api) }
      break
  }
  emit(state, node, { kind: "call", api, ...(receiver === undefined ? {} : { receiver }), args, result, heap: state.heap })
  return result
}

export const iterable = (ctx: ExecutionContext, value: Value): Reference | string | undefined =>
  typeof value === "string"
    ? value
    : isReference(value) && value.kind === "array"
      ? value
      : isReference(value) && value.kind === "external"
        ? { ...value, kind: "array", length: ctx.itemCount, boundedArray: true }
        : undefined

export const arrayLength = (state: State, receiver: Reference | string): number =>
  typeof receiver === "string" ? Array.from(receiver).length : Number(state.heap.get(receiver.id)?.get("length") ?? receiver.length ?? 0)

export const arrayItem = (ctx: ExecutionContext, state: State, node: TsNode, receiver: Reference | string, index: number): Value =>
  typeof receiver === "string" ? Array.from(receiver)[index] : readProperty(ctx, state, node, receiver, String(index), false)

export const expressionCut = (ctx: ExecutionContext, state: State): boolean => {
  if (++ctx.work > ctx.maxSteps * 4) {
    ctx.truncated = true
    issue(state, "Execution exceeded the aggregate operation bound.")
    state.completion = "throw"
    return true
  }
  if (++state.steps <= ctx.maxSteps && ctx.signal?.aborted !== true) return false
  ctx.truncated = true
  issue(state, ctx.signal?.aborted === true ? "Analysis was cancelled." : `Execution exceeded ${ctx.maxSteps} operations.`)
  state.completion = "throw"
  return true
}
