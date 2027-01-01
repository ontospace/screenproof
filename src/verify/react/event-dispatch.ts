import { heapKey, knownArray } from "./bindings"
import { invoke } from "./calls"
import { limitPaths, scheduleAwait } from "./execute"
import { disabledFor, eventField, hostTarget, syntheticEvent, typeFor, type EventHost } from "./host-events"
import { chain, done, fork, gap, literal, UNDEFINED, type Outcome, type RunState, type Runtime, type Value } from "./model"
import { choose, concrete } from "./values"

interface Listener {
  readonly owner: EventHost
  readonly key: string
  readonly callback: Value
}
interface Delivery {
  readonly value: Value
  readonly threw?: boolean
  readonly event: ReturnType<typeof syntheticEvent>
}
const nativeTargetOnly = new Set(["scroll", "scrollend", "mouseenter", "mouseleave", "pointerenter", "pointerleave"])
const sharedSynthetic = new Set(["change", "select", "beforeinput", "compositionstart", "compositionupdate", "compositionend"])

const listeners = (lineage: readonly EventHost[], type: string): readonly Listener[] => {
  const target = lineage.at(-1)
  const capture: Listener[] = [],
    bubble: Listener[] = []
  for (const owner of lineage) {
    for (const [key, callback] of owner.element.props) {
      if (typeFor(owner.element, key) !== type) continue
      const value = concrete(callback)
      if (value.kind === "literal" && value.value == null) continue
      if (key.endsWith("Capture")) capture.push({ owner, key, callback })
      else if (owner === target || !nativeTargetOnly.has(type)) bubble.unshift({ owner, key, callback })
    }
  }
  return [...capture, ...bubble]
}

export const eventKeys = (lineage: readonly EventHost[]): readonly string[] => {
  const target = lineage.at(-1)
  if (!target) return []
  const seen = new Map<string, string>()
  for (const host of lineage)
    for (const [key, callback] of host.element.props) {
      const type = typeFor(host.element, key)
      const value = concrete(callback)
      if (!type || seen.has(type) || (value.kind === "literal" && value.value == null)) continue
      if (host !== target && ((!key.endsWith("Capture") && nativeTargetOnly.has(type)) || typeFor(target.element, key) !== type)) continue
      seen.set(type, key)
    }
  return [...seen.values()]
}

/** One native dispatch has one update queue. React DOM's delegated capture
 * and bubble listeners see distinct synthetic events with a shared native
 * target. The change/select plugins collect both orders in one dispatch. */
export const dispatchReactEvent = async (initial: RunState, lineage: readonly EventHost[], key: string, observeThrow = false): Promise<readonly Outcome<Value>[]> => {
  const target = lineage.at(-1)
  if (!target) return []
  const type = typeFor(target.element, key)
  if (!type) return []
  const entries = listeners(lineage, type)
  if (!entries.length) return []
  const input = fork(initial)
  input.phase = "callback"
  input.fuel = 2500
  input.effectOwner = undefined
  input.dispatchTrace = []
  const disabled = disabledFor(target.element, type)
  const dispatch = async (state: RunState): Promise<readonly Outcome<Value>[]> => {
    const hosts = new Map(lineage.map((host) => [host, hostTarget(state, host)]))
    const receiver = hosts.get(target)!
    const split = !sharedSynthetic.has(type)
    const capture = split && entries[0]!.key.endsWith("Capture")
    let order: readonly Outcome<Delivery>[] = done(state, { event: syntheticEvent(state, type, receiver, capture ? 1 : 3, literal(false)), value: UNDEFINED })
    for (const listener of entries) {
      const { owner, callback } = listener
      order = limitPaths(
        await chain(order, async (s, delivery) => {
          const stopped = eventField(s, delivery.event, "@stopped")
          if (stopped.kind === "literal" && stopped.value === true) return done(s, delivery)
          const run = async (next: RunState): Promise<readonly Outcome<Delivery>[]> => {
            const phase = eventField(next, delivery.event, "eventPhase")
            const event =
              split && !listener.key.endsWith("Capture") && phase.kind === "literal" && phase.value === 1
                ? syntheticEvent(next, type, receiver, 3, eventField(next, delivery.event, "defaultPrevented"))
                : delivery.event
            const address = heapKey(event.id, "currentTarget")
            next.heap.set(address, hosts.get(owner)!)
            next.dispatchTrace = [...(next.dispatchTrace ?? []), owner.element.tag + "." + listener.key]
            const value = concrete(callback)
            if (value.kind !== "function" && value.kind !== "setter" && value.kind !== "api") {
              gap(next, owner.element.node, "An unresolved event listener may cancel propagation or queue an update.")
              return done(next, delivery)
            }
            return (await invoke(owner.rt, next, owner.rt.global, owner.element.node, callback, [event])).map((result) => {
              result.state.heap.set(address, literal(null))
              // React reports a thrown listener separately and continues the
              // listener queue. State writes before the throw still participate.
              if (result.kind === "await") {
                scheduleAwait(result.state, result)
                return { kind: "done" as const, state: result.state, value: { ...delivery, event } }
              }
              const chosen = owner === target && listener.key === key
              return {
                kind: "done" as const,
                state: result.state,
                value: { event, value: chosen ? result.value : delivery.value, threw: chosen ? result.kind === "throw" : delivery.threw },
              }
            })
          }
          const blocked = owner === target ? undefined : disabledFor(owner.element, type)
          return blocked ? await chain(choose(s, blocked), async (next, skip) => (skip ? done(next, delivery) : await run(next))) : await run(s)
        }),
        owner.element.node
      )
    }
    return await chain(order, async (next, delivery) => (observeThrow && delivery.threw ? [{ kind: "throw", state: next, value: delivery.value }] : done(next, delivery.value)))
  }
  return disabled ? await chain(choose(input, disabled), async (s, skip) => (skip ? [] : await dispatch(s))) : await dispatch(input)
}

export const componentEvents = (rt: Runtime, state: RunState, root: Value) => {
  const events: { lineage: readonly EventHost[]; key: string }[] = []
  const active = new Set<string>()
  const visit = (raw: Value, ancestors: readonly EventHost[]) => {
    const value = concrete(raw)
    const children = value.kind === "list" ? (value.materialized ?? value.trials.map((row) => row.output)) : knownArray(state, value)
    if (children && (value.kind === "list" || value.kind === "heap")) {
      if (active.has(value.id)) {
        gap(state, rt.component.node, "Recursive children have no finite event path.", "react/lost-updates")
        return
      }
      active.add(value.id)
      for (const child of children) visit(child, ancestors)
      active.delete(value.id)
    }
    if (value.kind !== "jsx") return
    const host = value.type?.kind === "literal" && typeof value.type.value === "string"
    const lineage = host ? [...ancestors, { rt, id: value.id, element: value }] : ancestors
    if (host) for (const key of eventKeys(lineage)) events.push({ lineage, key })
    for (const child of value.children) visit(child, lineage)
  }
  visit(root, [])
  return events
}
