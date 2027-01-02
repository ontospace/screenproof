import { arrayValue, heapAlloc, heapKey, HOOKS, knownArray, readMember, writeMember } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { api, opaque, atom, chain, done, fresh, gap, literal, UNDEFINED, type RunState, type RuntimeAdapter, type Value } from "../../react/model"
import { calc, concrete, valueKey } from "../../react/values"
import { requestMember, requestCall } from "../../react/request-host"
import { constructMap, mapEntries, mapOperation, sameValueZero } from "./map-host"
import { collectionHostCall } from "./collection-host"
import { nativeEventCall, nativeEventMember } from "./native-events"
import { zustandCall, zustandMember } from "./zustand-model"

const SET_MEMBERS = "@@screenproof/SetData"
const BINARY_VIEWS = new Map([
  ["ArrayBuffer", 1],
  ["Int8Array", 1],
  ["Uint8Array", 1],
  ["Uint8ClampedArray", 1],
  ["Uint16Array", 2],
  ["Int16Array", 2],
  ["Uint32Array", 4],
  ["Int32Array", 4],
  ["Float32Array", 4],
  ["Float64Array", 8],
  ["BigInt64Array", 8],
  ["BigUint64Array", 8],
])
const METHODS = new Set(["add", "delete", "clear", "has", "forEach", "values", "keys"])
const REACT = new Set([...HOOKS, "createContext", "createElement", "memo", "forwardRef", "lazy", "Fragment", "StrictMode", "Suspense", "Activity", "startTransition", "cache"])

const entries = (s: RunState, raw: Value): readonly Value[] | undefined => {
  const target = concrete(raw)
  if (target.kind !== "heap" || target.intrinsic !== "Set") return undefined
  const stored = s.heap.get(heapKey(target.id, SET_MEMBERS))
  return stored === undefined ? undefined : knownArray(s, stored)
}

/** The adapter exposes Set membership transitions by receiver and listener identity. */
export const deepReactHost: RuntimeAdapter = {
  globalValue(_rt, _s, name) {
    return BINARY_VIEWS.has(name) || ["Error", "TypeError", "RangeError", "JSON", "structuredClone", "WeakMap", "WeakSet", "RegExp", "Symbol"].includes(name)
      ? api(`global:${name}`)
      : undefined
  },
  importValue(module, name) {
    if (module === "zustand" && name === "create") return api("zustand:create")
    if (module === "react" && name === "*") return api("host:react")
    if (module === "react" && REACT.has(name)) return api(`react:${name}`)
    if ((module === "react-dom" || module === "react-dom/client" || module === "react-dom/server") && name === "*") return api(`host:${module}`)
    if (module === "react-dom" && name === "flushSync") return api("host:flushSync")
    if (module === "react-dom/client" && ["createRoot", "hydrateRoot"].includes(name)) return api(`host:${name}`)
    if (module === "react-dom/server" && ["renderToString", "renderToStaticMarkup", "renderToPipeableStream", "renderToReadableStream"].includes(name)) return api(`host:${name}`)
    if (module === "react-error-boundary" && name === "ErrorBoundary") return api("host:ErrorBoundary")
    return undefined
  },
  member(_rt, state, target, key, node) {
    const event = nativeEventMember(state, node, target, key)
    if (event !== undefined) return event
    const request = requestMember(_rt, state, target, key, node)
    if (request) return request
    const storeMember = zustandMember(target, key)
    if (storeMember !== undefined) return storeMember
    if (target.kind === "api" && target.name === "host:react") return REACT.has(key) ? api(`react:${key}`) : UNDEFINED
    if (target.kind === "api" && target.name.startsWith("host:react-dom")) return deepReactHost.importValue?.(target.name.slice("host:".length), key)
    if (target.kind === "api" && target.name === "host:root" && key === "render") return api("host:mount", target)
    if (target.kind === "api" && target.name === "global:Symbol" && key !== "for" && key !== "keyFor") return api("symbol:local:well-known:" + key)
    if (target.kind === "heap" && target.intrinsic === "Map") {
      if (key === "size") {
        const pairs = mapEntries(state, target)
        return pairs && literal(pairs.length)
      }
      if (["get", "set", "delete", "has", "clear"].includes(key)) return api(`map:${key}`, target)
    }
    const values = entries(state, target)
    if (values === undefined) return undefined
    if (key === "size") return literal(values.length)
    return METHODS.has(key) ? api(`set:${key}`, target) : undefined
  },
  construct(_rt, state, node, target, args) {
    if (target.kind === "api") {
      if (["global:Error", "global:TypeError", "global:RangeError"].includes(target.name)) {
        const name = target.name.slice(7)
        return done<Value>(state, {
          ...heapAlloc(state, "object", [
            ["name", literal(name)],
            ["message", args[0] ?? literal("")],
          ]),
          intrinsic: "Error",
        })
      }
      const view = target.name.startsWith("global:") ? target.name.slice("global:".length) : ""
      const width = BINARY_VIEWS.get(view)
      if (width !== undefined) {
        const input = concrete(args[0] ?? UNDEFINED)
        const seq = knownArray(state, input)
        const count = seq?.length ?? (input.kind === "literal" ? Number(input.value ?? 0) : NaN)
        if (!Number.isSafeInteger(count) || count < 0 || count > 65536 || (seq && view === "ArrayBuffer")) return undefined
        const props: [string, Value][] = [["byteLength", literal(count * width)]]
        if (view !== "ArrayBuffer") {
          props.push(["length", literal(count)])
          const big = view === "BigInt64Array" || view === "BigUint64Array"
          const BufferCtor = globalThis[view as "Uint8Array"]
          const data = new BufferCtor(count)
          for (let i = 0; i < count; i++) {
            const value = concrete(seq?.[i] ?? literal(big ? 0n : 0))
            if (value.kind !== "literal" || (big ? typeof value.value !== "bigint" : typeof value.value === "bigint")) return undefined
            data[i] = value.value as number
            props.push([String(i), literal(data[i])])
          }
        }
        return done<Value>(state, { ...heapAlloc(state, "object", props), intrinsic: "Binary" })
      }
      if (target.name === "global:Map") return constructMap(state, node, args[0] ?? UNDEFINED)
      for (const intrinsic of ["WeakMap", "WeakSet", "Date", "RegExp"] as const) {
        if (target.name !== "global:" + intrinsic) continue
        if (intrinsic.startsWith("Weak")) {
          const init = concrete(args[0] ?? UNDEFINED)
          if (!(init.kind === "literal" && init.value == null)) {
            const array = knownArray(state, init)
            if (!array) return undefined
            for (const item of array) {
              const key = intrinsic === "WeakMap" ? knownArray(state, item)?.[0] : item
              if (!key || !["heap", "function"].includes(concrete(key).kind)) return undefined
            }
          }
        }
        return done<Value>(state, { ...heapAlloc(state, "object"), intrinsic })
      }
    }
    if (target.kind !== "api" || target.name !== "global:Set") return undefined
    const first = concrete(args[0] ?? UNDEFINED)
    const input = first.kind === "literal" && first.value == null ? [] : knownArray(state, first)
    if (input === undefined) {
      gap(state, node, "Set constructor input has no finite iterator model.")
      return done(state, opaque(state, node))
    }
    const values: Value[] = []
    for (const item of input ?? []) {
      if (values.some((v) => sameValueZero(v, item) === undefined)) gap(state, node, "Set key equality is unresolved.")
      if (!values.some((v) => sameValueZero(v, item) === true)) values.push(item)
    }
    return done<Value>(state, { ...heapAlloc(state, "object", [[SET_MEMBERS, arrayValue(state, values)]]), intrinsic: "Set" })
  },
  iterate(state, target) {
    return entries(state, target)
  },
  async call(rt, state, frame, node, target, args) {
    if (
      target.kind === "atom" &&
      rt.program.ts.isCallExpression(node) &&
      (await rt.program.isPromiseType(node)) &&
      args.every((v) => v.kind !== "setter" && v.kind !== "function" && v.kind !== "heap" && v.kind !== "api")
    )
      return done<Value>(state, { ...atom(fresh(state, "external promise"), target.label, "input", "object"), intrinsic: "external-promise", producer: node })
    if (target.kind !== "api") return undefined
    if (target.name === "global:Symbol") return done(state, api("symbol:local:" + fresh(state, "symbol")))
    const event = nativeEventCall(state, node, target, args)
    if (event !== undefined) return event
    const request = await requestCall(rt, state, frame, node, target, args)
    if (request) return request
    const store = await zustandCall(rt, state, frame, node, target, args)
    if (store !== undefined) return store
    const collection = collectionHostCall(state, node, target.name, args, target.receiver)
    if (collection !== undefined) return collection
    if (target.name === "global:crypto.randomUUID") return done<Value>(state, { ...atom(fresh(state, "uuid"), "crypto.randomUUID()", "input", "string"), intrinsic: "uuid-v4" })
    if (target.name === "global:Math.random" || target.name === "global:Date.now") {
      const clock = target.name === "global:Date.now"
      const value: Extract<Value, { kind: "atom" }> = {
        ...atom(fresh(state, clock ? "clock" : "random"), clock ? "Date.now()" : "Math.random()", "input", "number"),
        intrinsic: clock ? "clock" : "random",
      }
      if (clock) state.choices.set(`${value.id}:integer`, { test: calc("safe", value), positive: true })
      else {
        state.choices.set(`${value.id}:nonnegative`, { test: calc(">=", value, literal(0)), positive: true })
        state.choices.set(`${value.id}:less-than-one`, { test: calc("<", value, literal(1)), positive: true })
      }
      return done(state, value)
    }
    if (target.name === "host:createRoot") return done(state, api("host:root"))
    if (target.name === "host:dom-blur" || target.name === "host:dom-focus") return done(state, UNDEFINED)
    if (target.name === "host:mount" || target.name === "host:hydrateRoot" || target.name.startsWith("host:renderTo")) return done(state, UNDEFINED)
    if (target.name === "host:flushSync") {
      if (args[0] === undefined) return done(state, UNDEFINED)
      return await invoke(rt, state, frame, node, args[0], [])
    }
    if (target.name === "react:memo" && args[0]?.kind === "function")
      return done(state, {
        kind: "component",
        id: fresh(state, "memo"),
        fn: args[0],
        name: args[0].node.name?.getText() ?? "memo component",
        wrapper: node,
        ...(args[1] === undefined ? {} : { comparator: args[1] }),
      })
    if (target.name === "react:useImperativeHandle") return done(state, UNDEFINED)
    if (target.name.startsWith("host:listener:")) {
      state.events?.push({ kind: "notification", listener: target, node, phase: state.phase, env: new Map(state.env), heap: new Map(state.heap) })
      return done(state, UNDEFINED)
    }
    if (target.name === "react:useOptimistic") return done(state, arrayValue(state, [args[0] ?? UNDEFINED, api("host:optimistic", args[1])]))
    if (target.name === "react:useActionState") {
      const payload = heapAlloc(state, "object", [
        ["function", args[0] ?? UNDEFINED],
        ["state", args[1] ?? UNDEFINED],
      ])
      return done(state, arrayValue(state, [args[1] ?? UNDEFINED, { kind: "api", name: "host:action", receiver: payload, owner: rt.instanceKey ?? "" }, literal(false)]))
    }
    if (target.name === "host:action" && target.receiver !== undefined) {
      const action = await readMember(rt, state, target.receiver, "function", node)
      const previous = await readMember(rt, state, target.receiver, "state", node)
      return (await invoke(rt, state, frame, node, action, [previous, ...args])).flatMap((out) => {
        if (out.kind === "await") return [out]
        out.state.events?.push({
          kind: "action-result",
          value: out.value,
          node,
          phase: out.state.phase,
          delivery: "ActionHook",
          owner: target.owner ?? "",
          threw: out.kind === "throw",
        })
        // The dispatch function is void. The result is delivered to the hook.
        return done(out.state, UNDEFINED)
      })
    }
    if (target.name === "react:startTransition" && args[0] !== undefined) {
      const origin = state.transitionOrigin
      const scope = state.transitionScope
      state.transitionScope = node
      state.transitionOrigin = origin ?? node
      return (await invoke(rt, state, frame, node, args[0], [])).flatMap((result) => {
        result.state.transitionOrigin = origin
        result.state.transitionScope = scope
        if (result.kind === "await") return [result]
        if (result.kind === "throw" || result.value.kind === "promise" || result.value.kind === "atom")
          result.state.events?.push({
            kind: "action-result",
            value: result.value,
            node,
            phase: result.state.phase,
            threw: result.kind === "throw",
            ...(target.owner === undefined ? { delivery: "StandaloneTransition" as const } : { delivery: "TransitionHook" as const, owner: target.owner }),
          })
        return done(result.state, UNDEFINED)
      })
    }
    if (target.name.startsWith("map:") && target.receiver?.kind === "heap") {
      return await mapOperation(rt, state, node, target.receiver, target.name.slice(4), args)
    }
    if (!target.name.startsWith("set:") || target.receiver === undefined) return undefined
    const receiver = target.receiver
    const before = entries(state, receiver)
    if (before === undefined) return undefined
    const first = args[0] ?? UNDEFINED
    const method = target.name.slice("set:".length)
    if (method === "forEach") {
      const visit = async (s: RunState, seen: readonly Value[]): Promise<Awaited<ReturnType<typeof invoke>>> => {
        const current = entries(s, receiver) ?? []
        const item = current.find((v) => !seen.some((x) => sameValueZero(v, x) === true))
        if (item === undefined) return done(s, UNDEFINED)
        if (seen.length >= 32) {
          gap(s, node, "Set iteration exceeded 32 distinct entries.")
          return done(s, UNDEFINED)
        }
        return await chain(await invoke(rt, s, frame, node, first, [item, item, receiver]), async (a) => await visit(a, [...seen, item]))
      }
      return await visit(state, [])
    }
    if (method === "values" || method === "keys") {
      gap(state, node, "An escaping Set iterator has no execution model.")
      return done(state, UNDEFINED)
    }
    if (method !== "clear" && before.some((v) => sameValueZero(v, first) === undefined)) gap(state, node, "Set membership comparison is unresolved.")
    const index = before.findIndex((v) => sameValueZero(v, first) === true)
    if (method === "has") return done(state, literal(index >= 0))
    const after = method === "clear" ? [] : method === "add" ? (index < 0 ? [...before, first] : before) : before.filter((_, i) => i !== index)
    writeMember(state, receiver, SET_MEMBERS, arrayValue(state, after), node)
    return done(state, method === "add" ? receiver : method === "delete" ? literal(index >= 0) : UNDEFINED)
  },
}

export const trackedSetEntries = entries

export const setRegistrations = (s: RunState): ReadonlyMap<string, readonly Value[]> => {
  const found = new Map<string, readonly Value[]>()
  for (const [address, val] of s.heap) {
    const [id, key] = JSON.parse(address) as [string, string]
    if (key !== SET_MEMBERS) continue
    found.set(id, knownArray(s, val) ?? [])
  }
  return found
}

export const setMembershipChanges = (state: RunState, from: number, upto: number): readonly { readonly key: string; readonly op: "add" | "delete" }[] =>
  (state.events?.slice(from, upto) ?? []).flatMap((event) => {
    if (event.kind !== "write" || !event.address.startsWith("[")) return []
    const [id, property] = JSON.parse(event.address) as [string, string]
    if (property !== SET_MEMBERS) return []
    const keys = (raw: Value) => (knownArray(state, raw) ?? []).map((v) => `${id}:${valueKey(v)}`)
    const before = keys(event.before)
    const after = keys(event.value)
    return [
      ...before.filter((key) => !after.includes(key)).map((key) => ({ key, op: "delete" as const })),
      ...after.filter((key) => !before.includes(key)).map((key) => ({ key, op: "add" as const })),
    ]
  })
