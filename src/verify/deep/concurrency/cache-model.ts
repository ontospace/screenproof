import type { CallExpression, Node } from "../../../lang/ts"
import { ModelLimit, type Actor, type Observation } from "./model-check"
import { network } from "./network"
import { runtime } from "./runtime"
import { ApiValue, FunctionValue, JsThrow, ObjectValue, PromiseValue, runtimeHeap, UnknownValue, type Eval, type Value } from "./runtime-values"
import type { SourceModel } from "./source"

export const keyData = function (value: Value): unknown {
  if (value === undefined || value === null) return null
  if (typeof value === "number") return Number.isFinite(value) ? value : null
  if (typeof value === "string" || typeof value === "boolean") return value
  if (Array.isArray(value)) return value.map(keyData)
  if (value instanceof ObjectValue && value.type === "object")
    return Object.fromEntries(
      [...value.properties]
        .filter(([, data]) => data !== undefined)
        .sort(([a], [b]) => a.localeCompare(b))
        .map(([name, data]) => [name, keyData(data)])
    )
  throw new ModelLimit("The cache key contains a value outside the supported serialized key model.")
}

export const keyLabel = function (value: unknown): string {
  if (Array.isArray(value)) return `[${value.map(keyLabel).join(", ")}]`
  if (value !== null && typeof value === "object")
    return `{ ${Object.entries(value)
      .map(([name, data]) => `${name}: ${keyLabel(data)}`)
      .join(", ")} }`
  return JSON.stringify(value)
}

export const sameKey = function (a: unknown, b: unknown): boolean {
  return JSON.stringify(a) === JSON.stringify(b)
}

export const partialKey = function (filter: unknown, query: unknown): boolean {
  if (filter === query) return true
  if (filter === null || typeof filter !== "object" || query === null || typeof query !== "object") return false
  return Object.keys(filter).every((name) => partialKey((filter as Record<string, unknown>)[name], (query as Record<string, unknown>)[name]))
}

export const rawKey = function (value: Value): unknown {
  if (value === undefined || value === null || typeof value === "number" || typeof value === "string" || typeof value === "boolean") return value
  if (Array.isArray(value)) return value.map(rawKey)
  if (value instanceof ObjectValue && value.type === "object") {
    return Object.fromEntries([...value.properties].sort(([a], [b]) => a.localeCompare(b)).map(([key, entry]) => [key, rawKey(entry)]))
  }
  throw new ModelLimit("The cache key contains an unresolved or non-JSON value.")
}

export interface Filter {
  readonly key: unknown
  readonly exact: boolean
}

export const filter = function (value: Value): Filter {
  if (value === undefined) return { key: undefined, exact: false }
  if (value instanceof ObjectValue) {
    for (const [key, prop] of value.properties) {
      if (prop !== undefined && !["queryKey", "exact"].includes(key)) throw new ModelLimit(`Query filter option ${key} needs runtime cache state.`)
    }
    const key = value.properties.get("queryKey")
    const exact = value.properties.get("exact")
    if (exact !== undefined && typeof exact !== "boolean") throw new ModelLimit("Cannot resolve the query filter's exact option.")
    return { key: key === undefined ? undefined : rawKey(key), exact: exact === true }
  }
  return { key: rawKey(value), exact: false }
}

export const matches = function (f: Filter, value: unknown): boolean {
  return f.key === undefined || (f.exact ? sameKey(f.key, value) : partialKey(f.key, value))
}

const includesItem = (value: Value, item: ObjectValue): boolean =>
  Array.isArray(value)
    ? value.some((child) => includesItem(child, item))
    : value === item || (value instanceof ObjectValue && value.properties.get("id") === item.properties.get("id"))

const itemValue = (id: string) => new ObjectValue("object", { id, title: id, name: id })

const observation = function (observations: Observation[], code: string, line: number, actual: number, message: string, detail: string): void {
  observations.push({ code, line, actual, limit: 0, message, detail })
}

export const cacheMutation = function (model: SourceModel, call: CallExpression, contract: "tanstack" | "zustand", action?: string) {
  const heap = runtimeHeap()
  const observations: Observation[] = []
  const cache = new Map<string, Value>()
  const defaults: Value[] = [itemValue("base")]
  const items = [itemValue("m1"), itemValue("m2")]
  const cancellations: { readonly filter: Filter; complete: boolean }[] = []
  const writes = new Map<string, { readonly key: unknown; readonly id: string; readonly line: number }>()
  const actors: Actor[] = []
  let firstStarted = false
  let peerCommitted = false
  let firstRolledBack = false
  let store: ObjectValue | undefined
  const net = network({ allowRejection: true })

  for (const [index, item] of items.entries()) {
    const ctx = runtime(
      model,
      heap,
      {
        ...net,
        async *call(api, args, node, rt) {
          switch (api.name) {
            case "query.useQueryClient":
              return new ApiValue("queryClient")
            case "queryClient.cancelQueries": {
              const record = { filter: filter(args[0]), complete: false }
              cancellations.push(record)
              return new PromiseValue({
                kind: "microtask",
                label: "query cancellation",
                resume: () => {
                  return [
                    {
                      label: "completes matching query cancellations",
                      get value() {
                        record.complete = true
                        return undefined
                      },
                    },
                  ]
                },
              })
            }
            case "queryClient.invalidateQueries":
            case "queryClient.resetQueries":
            case "queryClient.removeQueries":
              return undefined
            case "queryClient.getQueryData":
              return cache.get(JSON.stringify(keyData(args[0]))) ?? defaults
            case "queryClient.setQueryData": {
              const key = rawKey(args[0])
              const id = JSON.stringify(keyData(args[0]))
              const prior = cache.get(id) ?? defaults
              const value = args[1] instanceof FunctionValue ? yield* rt.invoke(args[1], [prior], node) : args[1]
              detectRollback(node, prior, value)
              if (value !== undefined) cache.set(id, value)
              if (includesItem(value, item) && !includesItem(prior, item)) writes.set(id, { key, id, line: model.line(node) })
              return value
            }
            case "zustand.get":
              return store
            case "zustand.set": {
              const delta = args[0] instanceof FunctionValue ? yield* rt.invoke(args[0], [store], node) : args[0]
              if (!(delta instanceof ObjectValue) || !store) throw new ModelLimit("Cannot determine the Zustand state update.")
              const updated = args[1] === true ? delta : new ObjectValue("object", { ...Object.fromEntries(store.properties), ...Object.fromEntries(delta.properties) })
              for (const [key, old] of store.properties) detectRollback(node, old, updated.properties.get(key))
              store = updated
              return undefined
            }
            default:
              if (api.name.startsWith("queryClient.")) throw new ModelLimit(`Cannot lower ${api.name}().`)
              return net.call(api, args, node, rt)
          }
        },
      },
      index
    )
    const detectRollback = function (node: Node, old: Value, value: Value): void {
      if (index !== 0 || !firstRolledBack || !peerCommitted) return
      const newer = items[1]!
      const erased = includesItem(old, newer) && !includesItem(value, newer)
      observation(
        observations,
        "optimistic-wholesale-rollback",
        model.line(node),
        Number(erased),
        "An optimistic rollback erases a concurrent committed update.",
        erased ? "Mutation #1 rollback erases committed Mutation #2 from the cache." : "Mutation #2 remains in the cache after rollback."
      )
    }
    actors.push({
      name: `Mutation #${index + 1} starts`,
      initiallyEnabled: () => index === 0 || firstStarted,
      async *run(): Eval<void> {
        firstStarted ||= index === 0
        const lexical = ctx.ambientScope(call)
        if (contract === "tanstack") {
          const optionsArg = call.arguments[0]
          if (!optionsArg) throw new ModelLimit("Mutation options are absent.")
          const options = yield* ctx.evaluate(optionsArg, lexical)
          if (!(options instanceof ObjectValue)) throw new ModelLimit("Cannot resolve useMutation callbacks.")
          const mutate = options.properties.get("onMutate")
          const onError = options.properties.get("onError")
          const onSuccess = options.properties.get("onSuccess")
          const context = mutate === undefined ? undefined : yield* ctx.invoke(mutate, [item], call)
          const outcome = yield { kind: "task", label: "mutation result", resume: () => [{ label: index === 0 ? "fails" : "commits", value: undefined }] }
          if (index === 0) {
            firstRolledBack = true
            const before = [...cache]
            if (onError !== undefined) yield* ctx.invoke(onError, [new ObjectValue("Error", { name: "Error", status: 500 }), item, context], call)
            for (const [id, value] of before) detectRollback(call, value, cache.get(id))
          } else {
            if (onSuccess !== undefined) yield* ctx.invoke(onSuccess, [outcome.value as Value, item, context], call)
            peerCommitted = true
          }
        } else {
          if (store === undefined) {
            const factory = call.arguments[0]
            if (!factory) throw new ModelLimit("Store factory is absent.")
            const initial = yield* ctx.invoke(yield* ctx.evaluate(factory, lexical), [new ApiValue("zustand.set"), new ApiValue("zustand.get")], call)
            if (!(initial instanceof ObjectValue)) throw new ModelLimit("Cannot determine the Zustand store shape.")
            store = initial
          }
          const fn = store.properties.get(action!)
          if (index === 0) firstRolledBack = true
          try {
            yield* ctx.invoke(fn, [item], call)
          } catch (error) {
            if (!(error instanceof JsThrow)) throw error
          }
          if (index === 1) peerCommitted = true
        }
      },
    })
  }
  if (contract === "tanstack") {
    actors.push({
      name: "Overlapping refetch resolves",
      initiallyEnabled: () => writes.size > 0,
      run() {
        for (const site of writes.values()) {
          const cancelled = cancellations.some((entry) => entry.complete && matches(entry.filter, site.key))
          observation(
            observations,
            "optimistic-missing-cancel",
            site.line,
            Number(!cancelled),
            "An in-flight refetch can overwrite optimistic cache data because matching cancellation has not completed.",
            cancelled ? `Cancellation covers ${keyLabel(site.key)}.` : `A previously started refetch for ${keyLabel(site.key)} survives the write.`
          )
          if (!cancelled) cache.set(site.id, defaults)
        }
      },
    })
  }
  return { actors, observations }
}

export const evaluateKeySites = function (model: SourceModel, query: CallExpression, op: CallExpression, swr: boolean) {
  const observations: Observation[] = []
  const heap = runtimeHeap()
  const ctx = runtime(model, heap, {}, 0)
  const actors: Actor[] = [
    {
      name: "Compare evaluated cache selector with registered query",
      async *run() {
        const targetArg = query.arguments[0]
        if (!targetArg) throw new ModelLimit("Query key argument is absent.")
        const target = yield* ctx.evaluate(targetArg, ctx.ambientScope(query))
        if (target instanceof UnknownValue) throw new ModelLimit(target.reason)
        const queryKey = swr ? target : target instanceof ObjectValue ? target.properties.get("queryKey") : target
        const key = swr ? keyData(queryKey) : rawKey(queryKey)
        if (key === undefined || key === null) throw new ModelLimit("Cannot resolve the registered query key.")
        const selectorArg = op.arguments[0]
        const selector = selectorArg ? yield* ctx.evaluate(selectorArg, ctx.ambientScope(op)) : undefined
        const filters = swr ? { key: keyData(selector), exact: true } : filter(selector)
        // Pair operations with the same declared collection. Filter predicates do not imply coverage.
        if (Array.isArray(key) && Array.isArray(filters.key) && filters.key.length > 0 && !sameKey(filters.key[0], key[0])) return
        const covered = matches(filters, key)
        observation(
          observations,
          "query-prefix-key-mismatch",
          model.line(op),
          Number(!covered),
          "The cache selector fails to cover a registered query on the same collection.",
          `${keyLabel(filters.key)} ${covered ? "matches" : "does not match"} ${keyLabel(key)} under ${swr ? "SWR exact key" : filters.exact ? "TanStack exact key" : "TanStack partial key"} semantics.`
        )
      },
    },
  ]
  return { actors, observations }
}
