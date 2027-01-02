import { flatMapAsync } from "../../../lang/ts/async"
import type { Node } from "../../../lang/ts"
import { symbolAsyncDispose, symbolDispose } from "./expressions"
import {
  fork,
  isKind,
  LIFECYCLE,
  nullish,
  step,
  unknown,
  widen,
  type Completion,
  type Engine,
  type Env,
  type Frame,
  type Model,
  type Ref,
  type Resource,
  type State,
  type Steps,
  type Value,
} from "./model"
import { codeUnits, sequence } from "./obligations"

export const dateParse = (model: Model, state: State, node: Node, value: Value, input?: string): Value => {
  if (isKind(value, "text") && ![...state.externals.keys()].some((view) => view.startsWith(`${value.id}:`))) {
    return dateParse(model, state, node, "2026-11-04 10:30", value.name)
  }
  if (typeof value !== "string") {
    model.issue(LIFECYCLE, node, "Date.parse accepts an unresolved string whose required format was not modeled.")
    return unknown("Date.parse input could not be projected to a concrete string.")
  }
  const valueUnits = codeUnits(value)
  const runtime = Date.parse(value)
  model.emit(state, {
    kind: "ground",
    rule: LIFECYCLE,
    site: model.location(node),
    subject: "Date.parse input format",
    property: "The input is within the ECMAScript Date Time String Format and avoids implementation-specific fallback parsing.",
    violation: "This date string is outside the portable ECMAScript Date Time String Format. Engines may interpret or reject it differently.",
    proposition: `PortableDate(${sequence(valueUnits, (unit) => unit)})`,
    evidence: {
      model: "ECMAScript Date Time String Format and implementation fallback",
      units: valueUnits,
      source: value,
      profileSample: Number.isNaN(runtime) ? "NaN" : runtime,
      engineProfiles: ["V8", "SpiderMonkey", "JavaScriptCore"],
      ...(input === undefined ? {} : { inputParameter: input }),
      localTimezoneMayDiffer: true,
    },
    replay: async () => ({
      input: value,
      ...(input === undefined ? {} : { entryArguments: { [input]: value } }),
      observedTimestamp: Number.isNaN(runtime) ? "NaN" : runtime,
      portability: "ECMAScript leaves the fallback parser implementation-defined",
    }),
  })
  // The current runtime observation is for evidence only. Unmodeled parsing
  // choices or timezone interpretation cannot become a downstream assertion.
  return unknown("Date.parse results need a fixed engine profile and local time zone.")
}

const modulesAndFrames = (engine: Engine, state: State, frame: Frame): Set<number> => {
  const strong = new Set<number>()
  const scanned = new Set<number>()
  const pending: (Env | Value)[] = [...engine.model.modules.values(), frame.env, ...state.jobs.flatMap((job) => [job.callback, ...job.args])]
  for (let cursor = 0; cursor < pending.length; cursor++) {
    const value = pending[cursor]
    if (typeof value === "object" && value !== null && "owner" in value) {
      if (scanned.has(value.id)) continue
      scanned.add(value.id)
      if (value.parent !== undefined) pending.push(value.parent)
      pending.push(value.thisValue)
      for (const [key, cell] of state.cells) if (key.startsWith(`${value.id}:`)) pending.push(cell)
    } else if (isKind(value, "ref") && !strong.has(value.id)) {
      strong.add(value.id)
      const object = state.heap.get(value.id)
      if (object !== undefined) pending.push(...object.properties.values(), ...(object.elements ?? []), object.promise)
    } else if (isKind(value, "function")) pending.push(value.env)
    else if (isKind(value, "intrinsic")) pending.push(value.receiver)
  }
  return strong
}

export const weakDeref = (engine: Engine, state: State, frame: Frame, receiver: Value): Steps => {
  const object = isKind(receiver, "ref") ? state.heap.get(receiver.id) : undefined
  const target = object?.target
  if (target === undefined) return step(widen(state, "WeakRef target identity is unresolved."), unknown("Unknown weak target."))
  const pinTurn = state.pins.get(target) ?? 0
  const missing = { kind: "weak-missing", target, pinTurn, turn: state.turn } as const
  if (state.collected.has(target)) return step(state, missing)
  const strong = modulesAndFrames(engine, state, frame).has(target)
  const next = strong || pinTurn === state.turn ? state : fork(state)
  const result: Ref = { kind: "ref", id: target, weak: { pinTurn, turn: state.turn, strong } }
  next.trace.push(`deref(${target}) at turn ${state.turn}`)
  next.pins.set(target, state.turn)
  if (strong || pinTurn === state.turn) return step(next, result)
  state.trace.push(`collect(${target}) before deref at turn ${state.turn}`)
  state.collected.add(target)
  return [
    { state: next, value: result },
    { state, value: missing },
  ]
}

export const advanceTurn = (s: State): State => ({ ...s, turn: s.turn + 1, trace: [...s.trace, `enter turn ${s.turn + 1}`] })

type Registration = Resource | "none" | { readonly failure: Value }
export const register = (model: Model, state: State, node: Node, value: Value, asynchronous: boolean): Registration => {
  const site = model.location(node)
  if (nullish(value)) return asynchronous ? { asynchronous, site } : "none"
  const object = isKind(value, "ref") ? state.heap.get(value.id) : undefined
  if (isKind(value, "unknown") || (isKind(value, "ref") && object === undefined)) {
    model.issue(LIFECYCLE, node, "The resource value or its disposal method is unresolved.")
    return { failure: value }
  }
  const asyncMethod = object?.properties.get(symbolAsyncDispose)
  const syncMethod = object?.properties.get(symbolDispose)
  const fallback = asynchronous && nullish(asyncMethod)
  const method = asynchronous && !fallback ? asyncMethod : syncMethod
  if (isKind(method, "unknown")) {
    model.issue(LIFECYCLE, node, "The selected disposal method is unresolved.")
    return { failure: method }
  }
  const invalid = object === undefined || (!isKind(method, "function") && !isKind(method, "intrinsic"))
  const classify = (v: Value): string => (nullish(v) ? "MissingMethod" : isKind(v, "function") || isKind(v, "intrinsic") ? "Callable" : "NonCallable")
  if (invalid) {
    const message = "TypeError: missing callable disposal method"
    model.emit(state, {
      kind: "ground",
      rule: LIFECYCLE,
      site,
      subject: "disposal registration",
      property: "The selected using resource exposes a callable disposal method.",
      violation: "Registering this non-null value throws because its selected disposal method is absent or noncallable.",
      proposition: `CallableDisposal(${classify(syncMethod)}, ${classify(asyncMethod)}, false, ${asynchronous})`,
      evidence: { model: "disposal method selection", sync: classify(syncMethod), async: classify(asyncMethod), asynchronous, fallback },
      replay: async () => ({ error: message }),
    })
    return {
      failure: model.alloc(state, {
        kind: "error",
        properties: new Map([
          ["name", "TypeError"],
          ["message", message],
        ]),
      }),
    }
  }
  if (!isKind(value, "ref")) return { failure: unknown("Disposal receiver identity is unresolved.") }
  state.heap.set(value.id, { ...object, resource: { site, disposed: object.resource?.disposed ?? false } })
  state.trace.push(`register(${value.id})`)
  return { id: value.id, method, receiver: value, asynchronous, fallback, site }
}

interface DisposeTrace {
  readonly resource: number
  readonly failure: Value
  readonly waited: boolean
  readonly invocationThrew: boolean
  readonly threw: boolean
}
interface DisposeResult {
  readonly completion: Completion
  readonly events: readonly DisposeTrace[]
  readonly needsAwait: boolean
  readonly hasAwaited: boolean
}

const wrapError = (model: Model, state: State, output: Completion, error: Value): Completion => ({
  kind: "throw",
  value:
    output.kind === "throw"
      ? model.alloc(state, {
          kind: "suppressed",
          properties: new Map([
            ["name", "SuppressedError"],
            ["error", error],
            ["suppressed", output.value],
          ]),
        })
      : error,
})

export const cleanup = async (engine: Engine, resources: readonly Resource[], s: State, f: Frame, completion: Completion, node: Node): Promise<Steps<Completion>> => {
  if (resources.length === 0) return step(s, completion)
  const model = engine.model
  const indexed = resources.map((resource) => ({ resource, token: model.id() }))
  let lanes: Steps<DisposeResult> = step(s, { completion, events: [], needsAwait: false, hasAwaited: false })
  for (const { resource, token } of indexed.toReversed())
    lanes = await flatMapAsync(lanes, async ({ state, value: before }) => {
      const needsEmptyAwait = !resource.asynchronous && before.needsAwait && !before.hasAwaited
      const prep = needsEmptyAwait ? await engine.awaitValue(undefined, state, f) : step(state, undefined)
      return await flatMapAsync(prep, async ({ state: next }) => {
        if (resource.method === undefined)
          return step(next, {
            ...before,
            needsAwait: true,
            events: [...before.events, { resource: token, failure: undefined, threw: false, waited: false, invocationThrew: false }],
          })
        next.trace.push(`dispose(${resource.id})`)
        return await flatMapAsync(
          await engine.invoke(resource.method, [], resource.receiver, next, { ...f, awaited: resource.asynchronous && !resource.fallback }, node),
          async ({ state: afterCall, value }) => {
            const promise = isKind(value, "ref") && afterCall.heap.get(value.id)?.kind === "promise"
            const invocationThrew = !resource.fallback && isKind(value, "exception")
            const waitResult = resource.asynchronous && !invocationThrew
            const actualWaitsForValue = waitResult && !resource.fallback
            if (promise)
              model.emit(next, {
                kind: "ground",
                rule: LIFECYCLE,
                site: resource.site,
                subject: "asynchronous disposal completion",
                property: "The disposal algorithm awaits the registered method's returned promise.",
                violation: "This using declaration discards the promise returned by the disposer. Use Symbol.asyncDispose with await using.",
                proposition: `DisposalAwaitsPromise(${resource.asynchronous}, ${resource.fallback ?? false})`,
                evidence: {
                  model: "disposal await mode and method resolution",
                  resource: resource.id,
                  asynchronous: resource.asynchronous,
                  syncFallback: resource.fallback,
                  trace: [...afterCall.trace],
                },
                replay: async () => (!actualWaitsForValue ? { promiseReturned: true, awaitedByDisposal: false } : undefined),
              })
            const forwarded =
              resource.fallback && isKind(value, "exception")
                ? model.alloc(afterCall, { kind: "promise", promise: value, properties: new Map() })
                : resource.fallback
                  ? undefined
                  : value
            const results = waitResult ? await engine.awaitValue(forwarded, afterCall, f) : step(afterCall, value)
            return results.map(({ state: after, value: result }) => {
              const object = resource.id === undefined ? undefined : after.heap.get(resource.id)
              if (resource.id !== undefined && object?.resource !== undefined) after.heap.set(resource.id, { ...object, resource: { ...object.resource, disposed: true } })
              const threw = isKind(result, "exception")
              return {
                state: after,
                value: {
                  completion: threw ? wrapError(model, after, before.completion, result.value) : before.completion,
                  events: [...before.events, { resource: token, waited: waitResult, invocationThrew, failure: threw ? result.value : undefined, threw }],
                  hasAwaited: before.hasAwaited || waitResult,
                  needsAwait: before.needsAwait && !needsEmptyAwait,
                },
              }
            })
          }
        )
      })
    })
  return await flatMapAsync(lanes, async ({ state, value }) =>
    (value.needsAwait && !value.hasAwaited ? await engine.awaitValue(undefined, state, f) : step(state, undefined)).map(({ state: next }) => {
      const ids = new Map<Value, number>()
      const errorId = (v: Value): number => {
        const id = ids.get(v) ?? ids.size + 1
        ids.set(v, id)
        return id
      }
      const encodeCompletion = (c: Completion): string => {
        if (c.kind !== "throw") return "Normal"
        const object = isKind(c.value, "ref") ? next.heap.get(c.value.id) : undefined
        if (object?.kind !== "suppressed") return `Threw(${errorId(c.value)})`
        return `Suppressed(${errorId(object.properties.get("error"))}, ${encodeCompletion({ kind: "throw", value: object.properties.get("suppressed") })})`
      }
      const actions = sequence(value.events, (event) => `DisposeStep(${event.resource}, ${event.threw ? errorId(event.failure) : 0}, ${event.invocationThrew}, ${event.waited})`)
      model.emit(next, {
        kind: "ground",
        rule: LIFECYCLE,
        site: resources[0]!.site,
        subject: "lexical disposal and error chain",
        property: "The reached completions drain registered resources in reverse order and preserve disposal errors through SuppressedError.",
        violation: "Disposal order or the propagated completion diverges from the resource stack.",
        proposition: `ValidDisposal(${sequence(indexed, ({ token, resource }) => `DisposeRegistration(${token}, ${resource.asynchronous}, ${resource.method !== undefined})`)}, ${actions}, ${encodeCompletion(completion)}, ${encodeCompletion(value.completion)})`,
        evidence: {
          model: "lexical disposal stack",
          registered: resources.map((r) => r.id ?? null),
          completion: value.completion.kind,
          trace: [...next.trace],
          errorChain: encodeCompletion(value.completion),
        },
        replay: async () => undefined,
      })
      return { state: next, value: value.completion }
    })
  )
}
