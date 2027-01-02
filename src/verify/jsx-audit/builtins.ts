import { flatMapAsync } from "../../lang/ts/async"
import type { Node } from "../../lang/ts"
import { appendText, asConstant, collectTerms, literal, op } from "../hydration/terms"
import { factoryElement } from "./elements"
import type { Execution } from "./execution-types"
import { inputValue } from "./inputs"
import {
  ARRAY_HOLE,
  bounded,
  builtin,
  constant,
  copyFields,
  done,
  EMPTY_PROPS,
  heap,
  modelGap,
  nullish,
  opaque,
  path,
  scalar,
  select,
  setField,
  thrown,
  UNDEFINED,
  unknownEffects,
  type Path,
  type Props,
  type State,
  type Value,
} from "./model"
import { jsString, truth } from "./operators"
import { allocateRecord, readArray, recordFromArray, spreadProps } from "./properties"

const FACTORY = new Set(["react.createElement", "jsx-runtime.jsx", "jsx-runtime.jsxs", "jsx-runtime.jsxDEV"])
const PASSIVE_REACT = new Set(["react.useDebugValue", "react.useImperativeHandle", "react.useEffect", "react.useLayoutEffect", "react.useInsertionEffect"])

export const containsSites = (ex: Execution, node: Node): boolean => {
  const file = node.getSourceFile()
  const mentions = [...(ex.model.candidates.get(file) ?? []), ...(ex.model.importSites.get(file) ?? [])]
  return mentions.some((site) => site.pos >= node.pos && site.end <= node.end)
}

const runReact = async (ex: Execution, state: State, name: string, args: readonly Value[], at: Node): Promise<Path[] | undefined> => {
  const first = args[0] ?? UNDEFINED
  if (FACTORY.has(name)) return await factoryElement(ex, state, args, at, name !== "react.createElement")
  if (name === "react.memo" || name === "react.forwardRef" || name === "react.useCallback") return done(state, first)
  if (name === "react.lazy") return done(state, builtin("react.lazy.component", first))
  if (name === "react.lazy.component") return done(state, opaque("A lazy component needs its bound loader."))
  if (name === "react.useMemo") return await ex.invoke(state, first, [], at)
  if (name === "react.useState" || name === "react.useReducer") {
    const reducer = name === "react.useReducer"
    const possibleInit = reducer ? args[2] : first
    const initArg = reducer ? [args[1] ?? UNDEFINED] : []
    const initialized = possibleInit?.kind === "function" ? await ex.invoke(state, possibleInit, initArg, at) : done(state, reducer ? (args[1] ?? UNDEFINED) : first)
    return await flatMapAsync(initialized, async (entry) => {
      if (entry.value.kind === "throw") return [entry]
      const { ts, checker } = ex.model.program
      const typed = ts.isCallExpression(at) ? at.typeArguments?.[0] : undefined
      let abstract: Path[] | undefined
      if (typed) abstract = await inputValue(ex.model, entry.state, await checker.getTypeFromTypeNode(typed), `state@${at.getStart()}`)
      else if (entry.value.kind === "scalar" && entry.value.term.sort !== "Int") {
        const term = ex.model.terms.variable(entry.value.term.sort, `state@${at.getSourceFile().fileName}:${at.getStart()}`)
        abstract = done(entry.state, scalar(term))
      }
      const reason = "Reachability of this React state requires a mounted update history."
      const possible = abstract ?? done(entry.state, opaque(reason))
      const upper = new Set(collectTerms(entry.state.conditions).variables.map(({ id }) => id))
      for (const summary of possible) {
        const terms = summary.value.kind === "scalar" ? [summary.value.term, ...summary.state.conditions] : summary.state.conditions
        for (const { id } of collectTerms(terms).variables) if (!upper.has(id)) ex.model.approximateInputs.set(id, reason)
      }
      return [entry, ...possible].map((slot) => recordFromArray(slot.state, [slot.value, builtin("react.dispatch")], at))
    })
  }
  if (name === "react.useRef") return [allocateRecord(state, setField(EMPTY_PROPS, "current", opaque("A ref's current value can differ between render calls."), at))]
  if (PASSIVE_REACT.has(name)) {
    if (first.kind === "function" && containsSites(ex, first.fn)) {
      // Effects can run after the render and later updates. An unsupported
      // scheduler must not turn callback-only sites into successful obligations.
      modelGap(ex.model, first.fn, "React schedules this callback after render; its reachable state can depend on intervening work.", state)
    }
    return done(state, UNDEFINED)
  }
  if (name === "react.dispatch") {
    if (first.kind === "function" && containsSites(ex, first.fn)) modelGap(ex.model, first.fn, "The React update scheduler controls invocation of this callback.", state)
    return done(state, UNDEFINED)
  }
  if (name === "react-dom.createRoot" || name === "react-dom.hydrateRoot") {
    if (name === "react-dom.hydrateRoot" && args[1]) await ex.render(state, args[1], at)
    return done(state, builtin("react-dom.root"))
  }
  if (name === "react-dom.root.render" || name === "react-dom.render") {
    await ex.render(state, first, at)
    return done(state, UNDEFINED)
  }
  return undefined
}

const runArray = async (ex: Execution, state: State, method: string, receiver: Value | undefined, args: readonly Value[], at: Node): Promise<Path[] | undefined> => {
  const array = receiver && readArray(state, receiver)
  if (!array || !receiver || receiver.kind !== "record" || array.length > 64) return undefined
  const callback = args[0] ?? UNDEFINED
  let candidates = done<Value[] | Value>(state, [])
  for (const [index, row] of array.entries()) {
    candidates = bounded(
      ex.model,
      at,
      await flatMapAsync(candidates, async (prior) => {
        if (!Array.isArray(prior.value)) return [prior]
        const props = prior.state.heap.get(receiver.id)
        if (!props?.fields.has(String(index))) return method === "map" ? done(prior.state, [...prior.value, ARRAY_HOLE]) : [prior]
        const members = prior.value
        const current = props.fields.get(String(index))?.value ?? row
        return await flatMapAsync(
          await ex.invoke(prior.state, callback, [current, scalar(literal(index)), receiver], at, args[1]),
          async (visit): Promise<Path<Value | Value[]>[]> => {
            if (visit.value.kind === "throw") return [visit]
            if (method === "forEach") return done(visit.state, members)
            if (method === "filter")
              return await select(
                visit.state,
                truth(visit.value),
                async (yes) => done(yes, [...members, current]),
                async (no) => done(no, members)
              )
            const flattened = method === "flatMap" ? readArray(visit.state, visit.value) : undefined
            return done(visit.state, [...members, ...(flattened ?? [visit.value])])
          }
        )
      })
    )
  }
  return candidates.map(({ state: next, value }) => (!Array.isArray(value) ? path(next, value) : method === "forEach" ? path(next, UNDEFINED) : recordFromArray(next, value, at)))
}

const runStringMethod = (state: State, name: string, receiver: Value | undefined, args: readonly Value[]): Path[] | undefined => {
  if (!receiver || receiver.kind !== "scalar" || receiver.term.sort !== "String") return undefined
  const text = receiver.term
  if (name === "toString" || name === "valueOf") return done(state, receiver)
  const raw = asConstant(text)
  if (typeof raw === "string" && args.length === 0) {
    if (name === "trim") return done(state, scalar(literal(raw.trim())))
    if (name === "toLowerCase") return done(state, scalar(literal(raw.toLowerCase())))
    if (name === "toUpperCase") return done(state, scalar(literal(raw.toUpperCase())))
  }
  if (name === "concat") {
    const pieces = args.map(jsString)
    if (pieces.every((piece) => piece !== undefined)) return done(state, scalar(appendText(text, ...pieces)))
  }
  if (args.length < 2 && (name === "startsWith" || name === "endsWith" || name === "includes")) {
    const needle = jsString(args[0] ?? UNDEFINED)
    if (!needle) return undefined
    if (name === "includes") return done(state, scalar(op("Bool", "str.contains", (haystack, part) => String(haystack).includes(String(part)), text, needle)))
    return done(state, scalar(op("Bool", name === "startsWith" ? "str.prefixof" : "str.suffixof", (part, haystack) => String(haystack)[name](String(part)), needle, text)))
  }
  return undefined
}

const closedJson = (state: State, value: Value, seen = new Set<number>()): unknown => {
  if (value.kind === "null") return null
  if (value.kind === "undefined") return undefined
  const raw = constant(value)
  if (raw !== undefined) return raw
  if (value.kind !== "record" || seen.has(value.id)) throw new Error("JSON conversion needs closed acyclic data.")
  const fields = state.heap.get(value.id)
  if (!fields || fields.open || fields.fields.has("toJSON")) throw new Error("Custom JSON conversion is unsupported.")
  seen.add(value.id)
  const array = readArray(state, value)
  const props = array
    ? array.map((item) => closedJson(state, item, seen))
    : Object.fromEntries([...fields.fields].map(([name, field]) => [name, closedJson(state, field.value, seen)]))
  seen.delete(value.id)
  return props
}

const runObject = async (ex: Execution, state: State, name: string, args: readonly Value[], at: Node): Promise<Path[] | undefined> => {
  const first = args[0] ?? UNDEFINED
  if (name === "Object.assign" && first.kind === "record") {
    let candidates = done<Props>(state, state.heap.get(first.id) ?? EMPTY_PROPS)
    for (const source of args.slice(1)) {
      candidates = bounded(
        ex.model,
        at,
        await flatMapAsync(candidates, async (prior) =>
          (await spreadProps(ex, prior.state, source, at)).map((spread) => {
            if (spread.value.fields.has("__proto__")) {
              const reason = "Object.assign may invoke the target's __proto__ setter."
              return path(unknownEffects(spread.state, reason), { ...EMPTY_PROPS, open: { node: at, value: opaque(reason) } })
            }
            return path(spread.state, copyFields(prior.value, spread.value, at))
          })
        )
      )
    }
    return candidates.map((entry) => path(heap(entry.state, first.id, entry.value), first))
  }
  if (name === "Object.keys" || name === "Object.values" || name === "Object.entries") {
    if (nullish(first)) return done(state, thrown("Object enumeration requires a non-nullish value."))
    return (await spreadProps(ex, state, first, at)).map((item) => {
      const fields = item.value.fields
      if (item.value.open) return path(item.state, opaque("Cannot enumerate an open record."))
      const ordered = Object.keys(Object.fromEntries(fields))
      let next = item.state
      const values = ordered.map((key) => {
        if (name === "Object.keys") return scalar(literal(key))
        const value = fields.get(key)?.value ?? UNDEFINED
        if (name === "Object.values") return value
        const tuple = recordFromArray(next, [scalar(literal(key)), value], at)
        next = tuple.state
        return tuple.value
      })
      return recordFromArray(next, values, at)
    })
  }
  if (name === "Array.isArray") {
    if (first.kind === "opaque" || first.kind === "input-record") return done(state, opaque("Cannot establish whether this input is an array."))
    return done(state, scalar(literal(first.kind === "record" && first.arrayLength !== undefined)))
  }
  if (name === "JSON.stringify" && args.length === 1) {
    try {
      const raw = JSON.stringify(closedJson(state, first))
      return done(state, raw === undefined ? UNDEFINED : scalar(literal(raw)))
    } catch {
      return done(state, opaque("JSON.stringify has no closed acyclic JSON input in this path."))
    }
  }
  return undefined
}

export const invokeBuiltin = async (ex: Execution, state: State, target: Extract<Value, { kind: "builtin" }>, args: readonly Value[], at: Node): Promise<Path[] | undefined> => {
  const { name, receiver } = target
  const first = args[0] ?? UNDEFINED
  if (name.startsWith("react.") || name.startsWith("react-dom.") || name.startsWith("jsx-runtime.")) return await runReact(ex, state, name, args, at)
  if (name === "set.has") {
    const items = target.receiver && readArray(state, target.receiver)
    if (!items) return done(state, opaque("Set contents are unresolved."))
    const key = constant(first)
    if (key === undefined) return done(state, opaque("Set lookup key is dynamic."))
    const constants = items.map(constant)
    if (constants.every((item) => item !== undefined)) return done(state, scalar(literal(constants.includes(key))))
    return done(state, opaque("Set contains unresolved values."))
  }
  if (name.startsWith("array.")) return await runArray(ex, state, name.slice(6), receiver, args, at)
  if (name.startsWith("string.")) return runStringMethod(state, name.slice(7), receiver, args)
  const object = await runObject(ex, state, name, args, at)
  if (object) return object
  if (name === "String") {
    const converted = args.length > 0 ? jsString(first) : literal("")
    if (converted) return done(state, scalar(converted))
  }
  if (name === "Boolean") {
    const result = truth(first)
    if (result) return done(state, scalar(result))
  }
  if (name === "Number") {
    const raw = constant(first)
    if (args.length === 0 || first.kind === "null") return done(state, scalar(literal(0)))
    if (raw !== undefined || first.kind === "undefined") return done(state, scalar(literal(Number(raw))))
    if (first.kind === "scalar" && first.term.sort === "Float64") return done(state, first)
  }
  return undefined
}
