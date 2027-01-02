import { api, fresh, ReactExplorationLimit, done, fork, gap, literal, UNDEFINED, type Primitive, type RunState, type Runtime, type RuntimeAdapter, type Value } from "./model"
import { heapAlloc, heapKey, readMember, REACT_FAMILY } from "./bindings"
import { invoke } from "./calls"
import { concrete, valueKey } from "./values"

/** A finite input heap. Reusing a record or a provider preserves its identity. */
export type ReactInput = Primitive | ReactProvider | readonly ReactInput[] | { readonly [property: string]: ReactInput }

/** Save an argument passed to a provider or deliver a response to a saved callback.
 * Registrations belong to the path on which they ran. They do not execute at render time. */
export interface ReactDelivery {
  /** Return an existing argument, preserving its identity. */
  readonly returnArgument?: number
  /** A service created by a constructor uses the supplied object as its instance. */
  readonly construct?: true
  /** Select a response from actual arguments at the call site. Each request
   * is a fresh promise. An unlisted key is an open obligation. */
  readonly responses?: {
    readonly argument: number
    readonly path?: readonly string[]
    readonly cases: readonly { readonly key: string | number | boolean; readonly value: ReactInput; readonly rejected?: true }[]
  }
  /** Only model a helper result for a single tuple of primitive arguments. */
  readonly constantArguments?: boolean
  readonly capture?: { readonly channel: string; readonly argument: number; readonly property: string }
  readonly deliver?: { readonly channel: string; readonly args: readonly ReactInput[] }
}

/** A stable external result, with optional explicit callback behavior.
 * A provider describes data. The verifier never executes the host application's code. */
export class ReactProvider {
  constructor(
    readonly result?: ReactInput,
    readonly actions?: ReactDelivery
  ) {}
}

export interface ReactEffectScenario {
  readonly name: string
  readonly component: string
  readonly props: ReactInput
  readonly imports: readonly { readonly from: string; readonly name: string; readonly value: ReactInput }[]
  /** Invoke the callback actually exposed on the rendered element, after mount. */
  readonly event?: { readonly prop: string; readonly element: string; readonly args?: readonly ReactInput[] }
}

export type ObserveRequest = (provider: ReactProvider, state: RunState, args: readonly Value[]) => boolean
interface Method {
  readonly provider: ReactProvider
  readonly actions: ReactDelivery | undefined
  readonly constantArguments: boolean
  readonly result: Value
  readonly capture: ReactDelivery["capture"]
  readonly deliver: { readonly channel: string; readonly args: readonly Value[] } | undefined
}

export const effectEnvironment = (state: RunState, scenario: ReactEffectScenario, observeRequest?: ObserveRequest) => {
  const allocated = new Map<object, Value>()
  const methods = new Map<string, Method>()
  const bindings = new Map<string, Value>()
  const materialize = (input: ReactInput): Value => {
    if (input === null || typeof input !== "object") return literal(input)
    const known = allocated.get(input)
    if (known) return known
    if (input instanceof ReactProvider) {
      const id = "scenario:" + allocated.size
      const value = api(id)
      allocated.set(input, value)
      const options = input.actions
      if (
        options &&
        [options.returnArgument !== undefined, options.responses !== undefined, !!options.construct, !!(options.capture || options.deliver || options.constantArguments)].filter(
          Boolean
        ).length > 1
      )
        throw new TypeError("A provider must have a single call behavior.")
      const argument = options?.returnArgument ?? options?.responses?.argument
      if (argument !== undefined && (!Number.isSafeInteger(argument) || argument < 0)) throw new TypeError("A provider argument index must be a nonnegative integer.")
      if (options?.construct && (input.result === null || typeof input.result !== "object")) throw new TypeError("A modeled constructor must supply an object.")
      const delivery = input.actions?.deliver
      if (input.actions?.responses) {
        const seen = new Set<string>()
        for (const item of input.actions.responses.cases) {
          const key = valueKey(literal(item.key))
          if (seen.has(key)) throw new Error("Duplicate response for " + key)
          seen.add(key)
          materialize(item.value)
        }
      }
      methods.set(id, {
        provider: input,
        actions: input.actions,
        constantArguments: input.actions?.constantArguments === true,
        result: materialize(input.result),
        capture: input.actions?.capture,
        deliver: delivery && { channel: delivery.channel, args: delivery.args.map(materialize) },
      })
      return value
    }
    const out = heapAlloc(state, Array.isArray(input) ? "array" : "object")
    allocated.set(input, out)
    for (const [key, field] of Object.entries(input)) state.heap.set(heapKey(out.id, key), materialize(field))
    if (Array.isArray(input)) state.heap.set(heapKey(out.id, "length"), literal(input.length))
    return out
  }
  for (const entry of scenario.imports) {
    if (REACT_FAMILY.has(entry.from)) throw new Error("React hooks must use the built-in React semantics.")
    const key = JSON.stringify([entry.from, entry.name])
    if (bindings.has(key)) throw new Error("Duplicate React scenario binding: " + key)
    bindings.set(key, materialize(entry.value))
  }
  const adapter: RuntimeAdapter = {
    importValue(from, name) {
      if (REACT_FAMILY.has(from) && from !== "react-native") return api("react:" + name)
      return bindings.get(JSON.stringify([from, name]))
    },
    construct(_rt, s, _node, target) {
      if (target.kind !== "api") return
      const method = methods.get(target.name)
      if (method?.actions?.construct) return done(s, method.result)
      return
    },
    async call(rt, s, f, n, target, args) {
      if (target.kind !== "api") return
      const method = methods.get(target.name)
      if (!method) return
      // During candidate discovery only, leave service calls pending so
      // the next render can reveal which arguments actually change.
      if (observeRequest?.(method.provider, s, args)) return done<Value>(s, { kind: "promise", id: fresh(s, "discovery"), result: UNDEFINED, pending: true })
      const { responses, returnArgument, construct } = method.actions ?? {}
      if (construct) throw new ReactExplorationLimit("A constructor was called as a provider function.")
      if (returnArgument !== undefined) return done(s, args[returnArgument] ?? UNDEFINED)
      if (responses) {
        let key = concrete(args[responses.argument] ?? UNDEFINED)
        for (const field of responses.path ?? []) {
          if (key.kind === "literal" && key.value == null) throw new ReactExplorationLimit("A request argument does not have the modeled field.")
          key = concrete(await readMember(rt, s, key, field, n))
        }
        const observed = key.kind === "literal" ? key.value : undefined
        const picked = responses.cases.find((item) => Object.is(item.key, observed))
        if (!picked) throw new ReactExplorationLimit("No provider response was supplied for " + valueKey(key))
        const id = fresh(s, "request")
        const response = { provider: target.name, key: valueKey(key) }
        return done<Value>(s, { kind: "promise", id, response, result: materialize(picked.value), ...(picked.rejected ? { rejected: true } : {}) })
      }
      // A stable host snapshot does not let us invent a constant answer
      // to an unknown computation over a changing object or state cell.
      // Scope the constraint to the current path, including its forks.
      if (method.constantArguments) {
        const values = args.map(concrete)
        const key = "provider-arguments:" + target.name
        const signature = JSON.stringify(values.map(valueKey))
        const old = s.env.get(key)
        if (values.some((v) => v.kind !== "literal") || (old && (old.kind !== "literal" || old.value !== signature))) {
          throw new ReactExplorationLimit("The external helper depends on mutable or changing arguments.")
        }
        s.env.set(key, literal(signature))
      }
      const { capture, deliver, result } = method
      if (capture) {
        const argument = args[capture.argument] ?? UNDEFINED
        const handler = await readMember(rt, s, argument, capture.property, n)
        s.env.set("scenario:" + capture.channel, handler)
      }
      if (!deliver) return done(s, result)
      const recipient = s.env.get("scenario:" + deliver.channel)
      if (!recipient || recipient.kind !== "function") {
        gap(s, n, "No callback was registered for this provider response.", "react/effect-termination")
        return done(s, result)
      }
      return (await invoke(rt, s, f, n, recipient, deliver.args)).map((out) => (out.kind === "done" ? { ...out, value: result } : out))
    },
  }
  return { adapter, materialize, props: materialize(scenario.props), args: scenario.event?.args?.map(materialize) ?? [] }
}

export const exposedHandlers = (root: Value, event: NonNullable<ReactEffectScenario["event"]>) => {
  const matches: { node: Extract<Value, { kind: "jsx" }>["node"]; handler: Value }[] = []
  const elements = [root]
  while (elements.length) {
    const v = concrete(elements.pop()!)
    if (v.kind !== "jsx") continue
    elements.push(...v.children)
    const handler = v.props.get(event.prop)
    const disabled = concrete(v.props.get("disabled") ?? UNDEFINED)
    if (v.tag === event.element && handler && disabled.kind === "literal" && !disabled.value) matches.push({ node: v.node, handler })
  }
  return matches
}

export const dispatchScenario = async (rt: Runtime, state: RunState, entry: ReturnType<typeof exposedHandlers>[number], args: readonly Value[]) => {
  const input = fork(state)
  input.phase = "callback"
  input.effectOwner = undefined
  return await invoke(rt, input, rt.global, entry.node, entry.handler, args)
}
