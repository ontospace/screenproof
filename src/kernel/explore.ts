import { computeDigest } from "../receipt"
/** Finite-state exploration for plugin invariants. The host owns state
 * identity, queue, bounds and trace reconstruction. No user-supplied hash. */
export type ModelState = null | boolean | number | string | readonly ModelState[] | { readonly [key: string]: ModelState }
export interface Step<S extends ModelState> {
  readonly event: string
  readonly state: S
}
export interface TransitionSystem<S extends ModelState> {
  readonly initial: S
  readonly next: (state: S) => Iterable<Step<S>>
  readonly invariant: (state: S) => boolean
}
export interface Exploration<S extends ModelState> {
  readonly status: "verified" | "refuted" | "inconclusive"
  readonly states: number
  readonly edges: number
  readonly graphDigest: string
  readonly trace?: readonly Step<S>[]
  readonly reason?: string
}
interface StateEntry<S extends ModelState> extends Step<S> {
  readonly key: string
  readonly parent?: StateEntry<S>
}

const encode = (state: ModelState, active = new Set<ModelState>()): string => {
  if (state === null || typeof state === "boolean" || typeof state === "string") return JSON.stringify(state)
  if (typeof state === "number" && Number.isFinite(state)) return Object.is(state, -0) ? "-0" : String(state)
  if (!state || typeof state !== "object" || active.has(state) || active.size >= 256) throw new Error("Expected a finite acyclic JSON state.")
  const keys = Object.keys(state)
  const array = Array.isArray(state)
  if (array ? state.length !== keys.length : Object.getPrototypeOf(state) !== Object.prototype) throw new Error("State must be a dense array or a plain record.")
  if (Reflect.ownKeys(state).length !== keys.length + (array ? 1 : 0)) throw new Error("Hidden state fields are unsupported.")
  active.add(state)
  const fields = keys.map((k, index) => {
    if (array && k !== String(index)) throw new Error("Array keys must be consecutive.")
    const property = Object.getOwnPropertyDescriptor(state, k)
    if (!property || !("value" in property)) throw new Error("Accessor properties are unsupported.")
    return JSON.stringify(k) + ":" + encode(property.value as ModelState, active)
  })
  active.delete(state)
  return (array ? "[" : "{") + fields.join(",") + (array ? "]" : "}")
}

/** Breadth-first reachability over finite, immutable, structural states.
 * Callbacks must be pure and refer only to the encoded state and fixed inputs. */
export const exploreModel = <S extends ModelState>(system: TransitionSystem<S>, maxStates: number, signal?: AbortSignal): Exploration<S> => {
  const queue: StateEntry<S>[] = []
  const seen = new Set<string>()
  const history: string[] = []
  const digest = () => computeDigest(JSON.stringify(history))
  let states = 0
  let edges = 0
  const incomplete = (reason: string): Exploration<S> => ({ status: "inconclusive", states, edges, graphDigest: digest(), reason })
  if (!Number.isSafeInteger(maxStates) || maxStates < 1) return incomplete("Invalid state budget.")
  try {
    const key = encode(system.initial)
    seen.add(key)
    queue.push({ key, event: "initial", state: system.initial })
    let capped = false
    for (let i = 0; i < queue.length; i++) {
      if (signal?.aborted) return incomplete("Cancelled.")
      const current = queue[i]!
      if (encode(current.state) !== current.key) return incomplete("A queued state was mutated.")
      const holds = system.invariant(current.state)
      if (typeof holds !== "boolean" || encode(current.state) !== current.key) return incomplete("The invariant must be a pure Boolean predicate.")
      history.push(JSON.stringify([current.key, holds]))
      states++
      if (!holds) {
        const trace: Step<S>[] = []
        for (let cursor: StateEntry<S> | undefined = current; cursor; cursor = cursor.parent) trace.push({ event: cursor.event, state: cursor.state })
        return { status: "refuted", states, edges, graphDigest: digest(), trace: trace.reverse() }
      }
      for (const step of system.next(current.state)) {
        if (typeof step.event !== "string") return incomplete("Expected a transition label.")
        if (++edges > maxStates * 256 || signal?.aborted) return incomplete("Transition budget exhausted or cancelled.")
        const target = encode(step.state)
        history.push(JSON.stringify([current.key, step.event, target]))
        if (seen.has(target)) continue
        if (queue.length >= maxStates) {
          capped = true
          continue
        }
        seen.add(target)
        queue.push({ event: step.event, state: step.state, key: target, parent: current })
      }
      if (encode(current.state) !== current.key) return incomplete("The transition function mutated its input.")
    }
    return capped ? incomplete("Reachable states exceeded the state budget.") : { status: "verified", states, edges, graphDigest: digest() }
  } catch (cause) {
    return incomplete(cause instanceof Error ? cause.message : "Cannot evaluate this transition system.")
  }
}
