import { flatMapAsync } from "../../lang/ts/async"
import { both, conditionTests, either, negate, type ConditionTest, type RouteCondition } from "../../check/routing/condition"
import type * as TS from "../../lang/ts"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { createFlowRuntime } from "./source-flow"
import { at, choose, empty, external, field, fields, keyOf, literal, one, opaque, stringOf, truth, type Datum, type FlowRuntime, type FlowState } from "./source-values"

const queryLib = "@tanstack/react-query"
const cacheApi = (value: Datum | undefined): value is Extract<Datum, { kind: "api" }> => value?.kind === "api" && value.module === "tanstack-cache"
export const cacheValue = (value: Datum | undefined, kind: string): value is Extract<Datum, { kind: "api" }> => cacheApi(value) && value.names[0] === kind

export interface QueryFilter {
  readonly row: Extract<Datum, { kind: "symbolic" }>
  readonly keep: RouteCondition
}
export interface OfflineRuntime {
  readonly runtime: FlowRuntime
  readonly filters: ReadonlyMap<string, QueryFilter>
  readonly lists: Set<string>
  readonly generated: Map<string, "uuid" | "clock" | "random">
}

const queryPart = (state: FlowState, v: Datum, seen: Set<number>): unknown => {
  if (v.kind === "literal" && typeof v.value !== "bigint") return [typeof v.value, v.value ?? null]
  if (v.kind === "symbolic") return ["parameter", v.key]
  if (v.kind !== "object" || seen.has(v.id)) throw new Error("Unmodeled query key")
  const object = state.heap.get(v.id)
  if (object === undefined) throw new Error("Unknown query key")
  seen.add(v.id)
  const parts = [...object.fields].filter(([key]) => !object.array || key !== "length")
  if (!object.array) parts.sort(([a], [b]) => a.localeCompare(b))
  const encoded = parts.map(([key, value]) => [key, queryPart(state, value, seen)])
  seen.delete(v.id)
  return [object.array ? "array" : "object", encoded]
}
const hashKey = (state: FlowState, value: Datum | undefined): string | undefined => {
  if (value === undefined || value.kind !== "object" || state.heap.get(value.id)?.array !== true) return undefined
  try {
    return JSON.stringify(queryPart(state, value, new Set()))
  } catch {
    return undefined
  }
}

export const sameKey = (v: Datum | undefined): v is Extract<Datum, { kind: "literal" }> => v?.kind === "literal" && typeof v.value === "string"

export const makeOfflineRuntime = (program: DataflowProgram): OfflineRuntime => {
  const filters = new Map<string, QueryFilter>()
  const lists = new Set<string>()
  const generated = new Map<string, "uuid" | "clock" | "random">()
  const runtime = createFlowRuntime(program, {
    symbolicList: (v) => cacheValue(v, "current") || lists.has(keyOf(v)),
    read(value, key, state) {
      if (value.kind === "object" && field(state, value, "screenproof.headers") !== undefined && (key === "set" || key === "append")) {
        return { ...external("wire-headers", key), recv: value }
      }
      return undefined
    },
    await(value, state, node) {
      if (value.kind !== "api") return undefined
      const fetch = value.module === "fetch" && value.names[0] === "response"
      const io = value.module === "storage"
      if (!fetch && !io) return undefined
      const event = fetch ? "request" : "storage"
      const outcome = runtime.input(node, `${event} succeeds`)
      const ready = truth(runtime, outcome)
      const success = choose(state, ready),
        failure = choose(state, negate(ready))
      if (success !== undefined) success.events.push({ kind: `${event}-success`, node, values: [value] })
      if (failure !== undefined) failure.events.push({ kind: `${event}-failure`, node, values: [value] })
      return [
        ...(success === undefined ? [] : one(success, value)),
        ...(failure === undefined ? [] : one({ ...failure, pendingThrow: runtime.input(node, `${event} rejection`) }, empty)),
      ]
    },
    async call(api, args, state, node) {
      const [name, id, method] = api.names
      if (api.module === queryLib && (name === "useQueryClient" || name === "QueryClient")) {
        return one(state, external("tanstack-client", "client", `${at(node)}:${node.pos}`))
      }
      if (api.module === queryLib && name === "mutationOptions") return one(state, args[0] ?? empty)
      if (api.module === queryLib && name === "useMutation") {
        state.events.push({ kind: "mutation", node, values: [args[0] ?? empty] })
        return one(state, external("tanstack-mutation", "handle"))
      }
      if (api.module === "tanstack-client") {
        if (method === "cancelQueries") return one(state, empty)
        if (method === "getQueryData" || method === "setQueryData") {
          const key = hashKey(state, args[0])
          if (key === undefined) return opaque(runtime, state, node, "Cannot resolve TanStack query cache key")
          const scoped = `${id}:${key}`
          const presenceSlot = `@query-cache:${scoped}:present`
          const existing = state.locals.get(presenceSlot)
          const hasCache = existing ?? runtime.input(node, "query cache exists", presenceSlot)
          const present = truth(runtime, hasCache)
          const branches = [
            { cache: choose(state, present), present: true },
            { cache: choose(state, negate(present)), present: false },
          ]
          return await flatMapAsync(branches, async ({ cache, present: exists }) => {
            if (cache === undefined) return []
            cache.locals.set(presenceSlot, literal(exists))
            if (method === "getQueryData") {
              cache.events.push({ kind: "cache-read", node, values: [literal(scoped), literal(exists)] })
              return one(cache, exists ? external("tanstack-cache", "snapshot", scoped) : empty)
            }
            const updater = args[1]
            if (updater === undefined) return opaque(runtime, cache, node, "Missing TanStack cache updater")
            const current = exists ? external("tanstack-cache", "current", scoped) : empty
            const outcomes = updater.kind === "function" ? await runtime.invoke(cache, updater, [current]) : one(cache, updater)
            return outcomes.map((value) => {
              if (value.value.kind === "literal" && value.value.value === undefined) return value
              value.state.locals.set(presenceSlot, literal(true))
              value.state.events.push({ kind: "cache-write", node, values: [literal(scoped), value.value, literal(exists)] })
              return value
            })
          })
        }
      }
      if (api.module === "tanstack-cache" && name === "current") {
        const callback = args[0]
        if (method === "concat")
          return one(state, { kind: "list", items: [{ spread: true, value: external("tanstack-cache", "current", id!) }, ...args.map((value) => ({ spread: false, value }))] })
        if (method === "filter" && callback?.kind === "function") {
          const row = runtime.input(node, "current cache row")
          const local = {
            ...state,
            events: [],
            locals: new Map(state.locals),
            globalObjects: new Set(state.globalObjects),
            heap: new Map([...state.heap].map(([key, obj]) => [key, { ...obj, fields: new Map(obj.fields) }])),
          }
          const outcomes = await runtime.invoke(local, callback, [row])
          if (outcomes.some((outcome) => outcome.state.issues.length > 0 || outcome.state.events.length > 0)) {
            return opaque(runtime, state, node, "Cache filter callback has unsupported effects")
          }
          const keep = either(...outcomes.map((outcome) => both(outcome.state.guard, truth(runtime, outcome.value))))
          filters.set(row.key, { row, keep })
          return one(state, external("tanstack-cache", "filtered", id!, row.key))
        }
      }
      if (api.module === "host" && name === "Headers") {
        const values = args[0] === undefined ? [] : [...(fields(state, args[0]) ?? [])].map(([k, v]) => [k.toLowerCase(), v] as const)
        if (args[0] !== undefined && fields(state, args[0]) === undefined) return undefined
        return one(state, runtime.alloc(state, false, [["screenproof.headers", literal(true)], ...values]))
      }
      if (api.module === "wire-headers" && api.recv?.kind === "object" && name === "set") {
        const key = stringOf(args[0])?.toLowerCase()
        const storage = state.heap.get(api.recv.id)
        if (key === undefined || storage === undefined) return undefined
        storage.fields.set(key, args[1] ?? empty)
        return one(state, empty)
      }
      if (api.module === "host" && name === "fetch") {
        const init = args[1]
        const headers = init === undefined ? undefined : field(state, init, "headers")
        const key = headers === undefined ? undefined : [...(fields(state, headers) ?? [])].find(([n]) => n.toLowerCase() === "idempotency-key")?.[1]
        state.events.push({
          kind: "send-request",
          node,
          values: [
            args[0] ?? empty,
            key ?? empty,
            headers !== undefined && fields(state, headers) === undefined ? literal(false) : literal(true),
            init === undefined ? empty : (field(state, init, "body") ?? empty),
            init === undefined ? empty : (field(state, init, "method") ?? empty),
          ],
        })
        return one(state, external("fetch", "response", `${eventSite(node)}:${state.events.length}`))
      }
      if (api.module === "host" && ((name === "crypto" && id === "randomUUID") || (name === "Date" && id === "now") || (name === "Math" && id === "random"))) {
        const value = runtime.input(node, node.getText())
        generated.set(value.key, name === "crypto" ? "uuid" : name === "Date" ? "clock" : "random")
        return one(state, value)
      }
      if (api.module === "host" && name === "JSON" && (id === "stringify" || id === "parse")) {
        return one(state, { ...external("serialization", id), ...(args[0] === undefined ? {} : { recv: args[0] }) })
      }
      if (api.module === "react" && (name === "useCallback" || name === "useMemo")) {
        const fn = args[0]
        if (fn?.kind !== "function") return undefined
        return name === "useCallback" ? one(state, fn) : await runtime.invoke(state, fn, [])
      }
      if (api.module === "fetch" && ["json", "text"].includes(id ?? "")) return one(state, runtime.input(node, node.getText()))
      if (api.module === "tanstack-mutation" && (id === "mutate" || id === "mutateAsync")) return one(state, empty)
      if (api.module === "@react-native-async-storage/async-storage" && (name === "default" || name === "AsyncStorage")) {
        if (id === "setItem") {
          const promise = external("storage", "write", `${eventSite(node)}:${runtime.activation()}`)
          state.events.push({ kind: "storage-write", node, values: [args[0] ?? empty, args[1] ?? empty, promise] })
          return one(state, promise)
        }
        if (id === "getItem") {
          const key = stringOf(args[0])
          if (key === undefined) return opaque(runtime, state, node, "AsyncStorage key is not fixed")
          const promise = external("storage", "read", key, `${eventSite(node)}:${runtime.activation()}`)
          state.events.push({ kind: "storage-read", node, values: [args[0]!, promise] })
          return one(state, promise)
        }
      }
      return undefined
    },
    allowOpaqueCall: (_node, args, callee) =>
      callee.kind === "api" && callee.module === "react" && args.every((arg) => arg.kind !== "function") && ["useState", "useRef", "useContext"].includes(callee.names[0] ?? ""),
  })
  return { runtime, filters, lists, generated }
}

const valueOnRow = (state: FlowState, current: Datum, read: Datum, row: Datum): Datum | undefined => {
  if (read.kind !== "symbolic" || row.kind !== "symbolic") return undefined
  if (read.key === row.key) return current
  if (read.base !== row.key) return undefined
  let value: Datum | undefined = current
  for (const part of read.path ?? []) value = value === undefined ? undefined : field(state, value, part)
  return value
}

/** Identify a comparison to the failed optimistic row from the data it carries. */
export const identityTest = (runtime: FlowRuntime, state: FlowState, filter: QueryFilter, optimistic: Datum): ConditionTest | undefined => {
  const choices = new Map<string, ConditionTest>()
  for (const test of conditionTests(filter.keep)) {
    if (test.kind !== "input") continue
    const cmp = runtime.tests.get(test.key)
    if (cmp?.kind !== "compare" || cmp.op !== "===") continue
    const a = valueOnRow(state, optimistic, cmp.left, filter.row)
    const b = valueOnRow(state, optimistic, cmp.right, filter.row)
    if ((a !== undefined && keyOf(a) === keyOf(cmp.right)) || (b !== undefined && keyOf(b) === keyOf(cmp.left))) choices.set(test.key, test)
  }
  return choices.size === 1 ? [...choices.values()][0] : undefined
}

export const eventSite = (node: TS.Node) => `${at(node)}:${node.pos}`
