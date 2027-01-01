import type { Node } from "../../lang/ts"
import { runArrayMethod } from "./arrays"
import { evaluateEnvironment } from "./environment"
import { readObjectFields, type Execution } from "./execute"
import { computeDigest } from "../../receipt"
import {
  allocate,
  attachIssue,
  branch,
  isCollection,
  isError,
  isMissing,
  isOpaque,
  opaque,
  scalar,
  sourceSite,
  NULL,
  slot,
  UNDEFINED,
  valueConstant,
  type Branch,
  type RenderState,
  type Value,
} from "./render-ir"
import { arrayItems, conditionOf, jsString, materialize, objectIsPrimitive, ownKeys } from "./render-values"
import { collectTerms, literal, not, op, type Sort, type Term } from "./terms"

const isFunction = (value: Value): boolean => value.tag === "function" || value.tag === "builtin"
const LATER_HOOKS = new Set(["react.useEffect", "react.useLayoutEffect", "react.useInsertionEffect", "react.useImperativeHandle", "react.useDebugValue"])
const SCALAR_METHODS = new Set(["trim", "toUpperCase", "toLowerCase", "toString", "valueOf", "slice", "substring", "startsWith", "endsWith", "includes"])

const makeArray = (ex: Execution, state: RenderState, values: readonly Value[], at: Node): Branch<Value> => {
  const identity = allocate(ex.ctx, state, at)
  return branch(identity.state, { tag: "array", ref: identity.value, items: values })
}

const stabilized = (state: RenderState, value: Value, key: string, seen = new Map<string, Value>()): Value => {
  if (!("ref" in value) || (!value.ref.startsWith("initial:") && !value.ref.startsWith("update:"))) return value
  const known = seen.get(value.ref)
  if (known) return known
  const ref = `${key}/${value.ref.slice(value.ref.indexOf(":") + 1)}`
  switch (value.tag) {
    case "object": {
      const fields = new Map<string, Value>()
      const held: Value = { ...value, ref, fields }
      seen.set(value.ref, held)
      for (const [name, item] of [...value.fields, ...(state.writes.get(value.ref) ?? [])]) fields.set(name, stabilized(state, item, key, seen))
      return held
    }
    case "array": {
      const items: (Value | undefined)[] = []
      const held: Value = { ...value, ref, items }
      seen.set(value.ref, held)
      for (const item of arrayItems(state, value)) items.push(item && stabilized(state, item, key, seen))
      return held
    }
    case "function":
    case "date":
    case "element":
      return { ...value, ref }
    default:
      return value
  }
}

const stableDependency = (value: Value): boolean => {
  if (isMissing(value)) return true
  if (value.tag === "scalar") return collectTerms([value.term]).variables.every((variable) => variable.world === undefined)
  return "ref" in value && (value.ref.startsWith("module:") || value.ref.startsWith("input:") || value.ref.startsWith("hook:"))
}

const hookKey = (state: RenderState, at: Node): string => `hook:${state.frame.id}:${sourceSite(at).key}`

const createElement = (ex: Execution, state: RenderState, args: readonly Value[], at: Node, automatic: boolean): Branch<Value>[] => {
  const target = args[0] ?? UNDEFINED
  const translated = target.tag === "scalar" ? valueConstant(target) : undefined
  const props = readObjectFields(state, args[1] ?? UNDEFINED)
  if (!props) return [branch(state, opaque(at, "React.createElement requires a known record of props."))]
  const identity = allocate(ex.ctx, state, at)
  const children = automatic ? [] : args.slice(2)
  const withChildren = new Map(props)
  if (automatic && args[2] && args[2].tag !== "undefined" && (props.get("key")?.tag ?? "undefined") === "undefined") withChildren.set("key", args[2])
  if (children.length === 1) withChildren.set("children", children[0]!)
  else if (children.length > 1) withChildren.set("children", { tag: "array", ref: identity.value + "/children", items: children })
  return [
    branch(identity.state, {
      tag: "element",
      target: typeof translated === "string" ? translated : target,
      props: withChildren,
      node: at,
      ref: identity.value,
      site: sourceSite(at),
    }),
  ]
}

const react = async (ex: Execution, state: RenderState, name: string, args: readonly Value[], at: Node): Promise<Branch<Value>[] | undefined> => {
  const first = args[0] ?? UNDEFINED
  if (LATER_HOOKS.has(name)) return [branch(state, UNDEFINED)]
  if (name === "react.useState" || name === "react.useReducer") {
    const init = name === "react.useReducer" ? args[2] : first
    const input = name === "react.useReducer" ? [args[1] ?? UNDEFINED] : []
    const initial = init && isFunction(init) ? await ex.invoke(state, init, input, at) : [branch(state, name === "react.useReducer" ? (args[1] ?? UNDEFINED) : first)]
    return initial.map((result) => {
      if (isError(result.value)) return result
      const stored = stabilized(result.state, result.value, hookKey(state, at))
      return makeArray(ex, result.state, [stored, { tag: "builtin", name: "react.dispatch" }], at)
    })
  }
  if (name === "react.useMemo" || name === "react.useCallback") {
    const deps = args[1]
    const stable = deps?.tag === "array" && arrayItems(state, deps).every((value) => value !== undefined && stableDependency(value))
    const results = name === "react.useMemo" ? await ex.invoke(state, first, [], at) : [branch(state, first)]
    return results.map((result) => branch(result.state, stable ? stabilized(result.state, result.value, hookKey(state, at)) : result.value))
  }
  if (name === "react.useRef") {
    return [branch(state, { tag: "object", ref: hookKey(state, at), fields: new Map([["current", first]]) })]
  }
  if (name === "react.memo") {
    const identity = allocate(ex.ctx, state, at)
    const comparator = args[1]
    return [branch(identity.state, { tag: "memo", ref: identity.value, component: first, ...(comparator && !isMissing(comparator) ? { compare: comparator } : {}) })]
  }
  if (name === "react.createContext") {
    const identity = allocate(ex.ctx, state, at)
    return [branch(identity.state, { tag: "context", ref: identity.value, defaultValue: first })]
  }
  if (name === "react.useContext" && first.tag === "context") return await materialize(ex.ctx, state, ex.ctx.contextValues.get(first.ref) ?? first.defaultValue, at)
  if (name === "react.useSyncExternalStore") {
    const snapshot = ex.ctx.purpose === "hydration" ? args[2] : args[1]
    if (snapshot) return await ex.invoke(state, snapshot, [], at)
    return [branch(state, { tag: "error", site: sourceSite(at), message: "This initial render has no required store snapshot function." })]
  }
  if (name === "react.createElement" || name === "react.jsx" || name === "react.jsxs" || name === "react.jsxDEV")
    return createElement(ex, state, args, at, name !== "react.createElement")
  if (name === "react.forwardRef") {
    if (first.tag !== "function") return [branch(state, opaque(at, "Unresolved React.forwardRef callback."))]
    return [branch(state, first)]
  }
  if (name === "react.dispatch") {
    const reason = "A render-time state update can cause additional render passes."
    return [branch(attachIssue(state, sourceSite(at), reason), opaque(at, reason))]
  }
  return undefined
}

const knownRecord = (state: RenderState, value: Value): unknown => {
  if (value.tag === "null") return null
  if (value.tag === "undefined") return undefined
  if (value.tag === "array") return arrayItems(state, value).map((entry) => entry && knownRecord(state, entry))
  const fields = readObjectFields(state, value)
  if (fields) return Object.fromEntries([...fields].map(([name, field]) => [name, knownRecord(state, field)]))
  if (value.tag === "scalar" && value.term.kind === "constant") return value.term.value
  throw new Error("Unknown encoding.")
}

const builtinObject = (ex: Execution, state: RenderState, name: string, args: readonly Value[], at: Node): Branch<Value>[] | undefined => {
  const first = args[0] ?? UNDEFINED
  if (name === "Object.is") {
    const result = objectIsPrimitive(first, args[1] ?? UNDEFINED)
    return [branch(state, result ? scalar(result) : opaque(at, "Object.is compares unresolved runtime references."))]
  }
  if (name === "Object.keys" || name === "Object.values" || name === "Object.entries") {
    const keys = ownKeys(state, first)
    if (!keys) return [branch(state, opaque(at, "Object enumeration has an unknown shape."))]
    const ordered = Object.keys(Object.fromEntries(keys.map((key) => [key, true])))
    if (name === "Object.keys")
      return [
        makeArray(
          ex,
          state,
          ordered.map((key) => scalar(literal(key))),
          at
        ),
      ]
    const fieldValues = readObjectFields(state, first)
    if (!fieldValues) return [branch(state, opaque(at, "Cannot resolve enumerated values."))]
    if (name === "Object.values")
      return [
        makeArray(
          ex,
          state,
          ordered.map((key) => fieldValues.get(key) ?? UNDEFINED),
          at
        ),
      ]
    const identity = allocate(ex.ctx, state, at)
    const items: Value[] = ordered.map((key, i) => ({ tag: "array", ref: identity.value + `/${i}`, items: [scalar(literal(key)), fieldValues.get(key) ?? UNDEFINED] }))
    return [branch(identity.state, { tag: "array", ref: identity.value, items })]
  }
  if (name === "JSON.stringify" && args.length === 1) {
    try {
      const serialized = JSON.stringify(knownRecord(state, first))
      return [branch(state, serialized === undefined ? UNDEFINED : scalar(literal(serialized)))]
    } catch {
      return [branch(state, opaque(at, "JSON.stringify requires a closed record or primitive."))]
    }
  }
  return undefined
}

const scalarMethod = (ex: Execution, state: RenderState, name: string, receiver: Extract<Value, { tag: "scalar" }>, args: readonly Value[], at: Node): Branch<Value>[] => {
  const operation = name.slice("scalar.".length)
  if (!SCALAR_METHODS.has(operation)) return [branch(state, opaque(at, `Unsupported primitive method: ${operation}.`))]
  const term = receiver.term
  if (operation === "toString" && !args.length) {
    const rendered = jsString(receiver)
    return [branch(state, rendered ? scalar(rendered) : opaque(at, "Unsupported primitive coercion."))]
  }
  if (operation === "valueOf" && !args.length) return [branch(state, receiver)]
  if (term.sort === "String" && ["trim", "toUpperCase", "toLowerCase"].includes(operation) && !args.length) {
    return [branch(state, scalar(op("String", `uf_string_${operation}`, (value) => (value as string)[operation as "trim"](), term)))]
  }
  if (term.sort === "String" && ["startsWith", "endsWith", "includes"].includes(operation) && args.length === 1) {
    const argument = jsString(args[0]!)
    if (!argument) return [branch(state, opaque(at, "String search argument coercion is unknown."))]
    const code = operation === "startsWith" ? "str.prefixof" : operation === "endsWith" ? "str.suffixof" : "str.contains"
    return operation === "includes"
      ? [branch(state, scalar(op("Bool", code, (haystack, needle) => (haystack as string).includes(needle as string), term, argument)))]
      : [branch(state, scalar(op("Bool", code, (needle, haystack) => (haystack as string)[operation as "startsWith"](needle as string), argument, term)))]
  }
  if (term.sort === "String" && (operation === "slice" || operation === "substring") && args.length <= 2) {
    const start = valueConstant(args[0] ?? UNDEFINED)
    const stop = valueConstant(args[1] ?? UNDEFINED)
    if ((start === undefined || typeof start === "number") && (stop === undefined || typeof stop === "number")) {
      const fn = (v: string) => v[operation](start ?? 0, stop)
      const bound0 = start === undefined ? "undef" : String(start).replaceAll(/[^a-z0-9]/gi, "_")
      const bound1 = stop === undefined ? "undef" : String(stop).replaceAll(/[^a-z0-9]/gi, "_")
      return [branch(state, scalar(op("String", `uf_${operation}_${bound0}_${bound1}`, (v) => fn(v as string), term)))]
    }
  }
  return [branch(state, opaque(at, `Cannot lower primitive method ${operation} with these argument types.`))]
}

const callTrustedHelper = async (ex: Execution, state: RenderState, label: string, args: readonly Value[], at: Node): Promise<Branch<Value>[] | undefined> => {
  const { ts, checker } = ex.ctx.program
  const callee = ts.isCallExpression(at) ? at.expression.getText() : label
  if (!ex.ctx.pureHelpers.has(label) && !ex.ctx.pureHelpers.has(callee)) return undefined
  const signature = ts.isCallExpression(at) ? await checker.getResolvedSignature(at) : undefined
  const type = signature && (await checker.getReturnTypeOfSignature(signature))
  const typeTag = type && (await checker.typeToString(type))
  const sort: Sort | undefined = typeTag === "string" ? "String" : typeTag === "number" ? "Float64" : typeTag === "boolean" ? "Bool" : undefined
  const scalarArgs = args.flatMap((argument) => (argument.tag === "scalar" ? [argument.term] : []))
  if (!sort || scalarArgs.length !== args.length) return [branch(state, opaque(at, "The declared pure helper has an unsupported input or result type."))]
  const symbol = computeDigest(JSON.stringify([label, sort, scalarArgs.map((argument) => argument.sort)])).slice(0, 20)
  if (scalarArgs.length === 0) return [branch(state, scalar(ex.ctx.terms.variable(sort, `pure helper ${symbol}`)))]
  const value: Term = {
    kind: "operation",
    sort,
    code: `uf_pure_${symbol}`,
    args: scalarArgs,
    evaluate: () => {
      throw new Error("The pure helper has no concrete replay implementation.")
    },
  }
  return [branch(state, scalar(value))]
}

export const runBuiltin = async (ex: Execution, state: RenderState, fn: Extract<Value, { tag: "builtin" }>, args: readonly Value[], at: Node): Promise<Branch<Value>[]> => {
  const { name, receiver } = fn
  if (name.startsWith("react.")) {
    const hook = await react(ex, state, name, args, at)
    if (hook) return hook
  }
  if (name.startsWith("browser.localStorage.") || name.startsWith("browser.sessionStorage.")) {
    const store = name.slice(0, name.lastIndexOf("."))
    const operation = name.slice(store.length + 1)
    if (operation === "clear") {
      const slots = new Map(state.slots)
      for (const key of slots.keys()) if (key.startsWith(store + ":")) slots.delete(key)
      return [branch(slot({ ...state, slots }, store, scalar(literal(true))), UNDEFINED)]
    }
    const key = args[0] && valueConstant(args[0])
    if (typeof key !== "string")
      return [branch(attachIssue(state, sourceSite(at), "A dynamic Storage key may alias another render access."), opaque(at, "Unresolved Storage key."))]
    const address = store + ":" + key
    if (operation === "removeItem") return [branch(slot(state, address, NULL), UNDEFINED)]
    if (operation === "setItem" && args[1]) {
      const stored = jsString(args[1])
      if (stored) return [branch(slot(state, address, scalar(stored)), UNDEFINED)]
    }
    if (operation === "getItem") {
      const prior = state.slots.get(address)
      if (prior || state.slots.has(store)) return [branch(state, prior ?? NULL)]
      const present = ex.ctx.terms.variable("Bool", address + ".present", { world: ex.ctx.world })
      const value = scalar(ex.ctx.terms.variable("String", address + ".value", { world: ex.ctx.world }))
      return [
        branch(slot({ ...state, guards: [...state.guards, present] }, address, value), value),
        branch(slot({ ...state, guards: [...state.guards, not(present)] }, address, NULL), NULL),
      ]
    }
  }
  const env = evaluateEnvironment(ex, state, name, receiver, args, at)
  if (env) return [env]
  if (name.startsWith("array.") && receiver && isCollection(receiver)) return await runArrayMethod(ex, state, receiver, name.slice(6), args, at)
  if (name.startsWith("scalar.") && receiver?.tag === "scalar") return scalarMethod(ex, state, name, receiver, args, at)
  if (name === "Boolean") {
    const term = conditionOf(args[0] ?? UNDEFINED)
    return [branch(state, term ? scalar(term) : opaque(at, "Cannot coerce the value to boolean."))]
  }
  if (name === "String") {
    const term = args.length ? jsString(args[0]!) : literal("")
    return [branch(state, term ? scalar(term) : opaque(at, "Cannot coerce the value to string."))]
  }
  if (name === "Number") {
    const first = args[0]
    if (first?.tag === "scalar" && first.term.sort === "Float64") return [branch(state, first)]
    const known = first && valueConstant(first)
    if (known !== undefined || !first || isMissing(first)) return [branch(state, scalar(literal(!first || first.tag === "null" ? 0 : Number(known))))]
    return [branch(state, opaque(at, "Symbolic Number conversion is outside the render model."))]
  }
  if (name === "Array.isArray") {
    const value = args[0]
    return [branch(state, value && isOpaque(value) ? value : scalar(literal(Boolean(value && isCollection(value)))))]
  }
  const knownObject = builtinObject(ex, state, name, args, at)
  if (knownObject) return knownObject
  if (name === "Math.abs" && args[0]?.tag === "scalar" && args[0].term.sort === "Float64") {
    return [branch(state, scalar(op("Float64", "fp.abs", (x) => Math.abs(x as number), args[0].term)))]
  }
  if (name.startsWith("Math.") && args.every((a) => typeof valueConstant(a) === "number")) {
    const operation = name.slice(5)
    if (operation === "min" || operation === "max" || operation === "floor" || operation === "ceil" || operation === "round" || operation === "trunc") {
      const values = args.map((a) => valueConstant(a) as number)
      const number = operation === "min" || operation === "max" ? Math[operation](...values) : Math[operation](values[0] ?? NaN)
      return [branch(state, scalar(literal(number)))]
    }
  }
  const location = sourceSite(at)
  const label = name.startsWith("external:") ? name.slice(9) : name
  const pure = await callTrustedHelper(ex, state, label, args, at)
  if (pure) return pure
  const next = attachIssue(state, location, `Effects of external render call ${label} are unresolved.`)
  return [branch(next, { tag: "assumed-external", site: location, label })]
}
