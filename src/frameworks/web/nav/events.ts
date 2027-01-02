import type { Node } from "../../../lang/ts"
import { Boundary } from "./model"
import { isCallable, type VM } from "./vm"
import { JavaScriptThrow, Native, RecordValue, asPrimitive, type Value } from "./values"

interface Listener {
  readonly callback: Value
  readonly capture: boolean
  readonly once: boolean
  readonly passive: boolean
  readonly property: boolean
  readonly signal?: EventSignal
}

export class EventTargetValue extends RecordValue {
  readonly listeners = new Map<string, Listener[]>()
  constructor(type: string) {
    super(type)
  }

  listens(type: string): boolean {
    return this.listeners.get(type)?.some((listener) => !listener.signal?.aborted) ?? false
  }
}

export class EventSignal extends EventTargetValue {
  aborted = false
  readonly subscribers = new Set<() => void>()
  constructor() {
    super("AbortSignal")
  }
}

export class EventValue extends RecordValue {
  target: EventTargetValue | null = null
  current: EventTargetValue | null = null
  cancelled = false
  stopped = false
  immediate = false
  passive = false
  dispatching = false
  constructor(
    readonly event: string,
    readonly bubbles: boolean,
    readonly cancelable: boolean
  ) {
    super("Event")
  }
}

const listenerOptions = (value: Value): { capture: boolean; once: boolean; passive: boolean; signal?: EventSignal } => {
  const options = value instanceof RecordValue ? value.fields : undefined
  const signal = options?.get("signal")
  if (signal !== undefined && !(signal instanceof EventSignal)) throw new Boundary("Event listener signal must be a modeled AbortSignal.")
  return {
    capture: typeof value === "boolean" ? value : Boolean(options?.get("capture")),
    once: Boolean(options?.get("once")),
    passive: Boolean(options?.get("passive")),
    ...(signal === undefined ? {} : { signal }),
  }
}

export class Events {
  constructor(
    readonly vm: () => VM,
    readonly parents: (receiver: EventTargetValue) => readonly EventTargetValue[]
  ) {}

  set(target: EventTargetValue, type: string, callback: Value, jsx = false): void {
    const prior = target.listeners.get(type) ?? []
    const index = prior.findIndex((listener) => listener.property)
    if (index >= 0 && !isCallable(callback)) prior.splice(index, 1)
    else if (isCallable(callback)) {
      const listener = { callback, capture: false, once: false, passive: false, property: true, ...(jsx ? { jsx: true } : {}) }
      if (index < 0) prior.push(listener)
      else prior[index] = listener
    }
    target.listeners.set(type, prior)
  }

  async invoke(target: EventTargetValue, key: string, args: readonly Value[], node: Node): Promise<Value> {
    if (key === "dispatchEvent") {
      if (!(args[0] instanceof EventValue)) throw new JavaScriptThrow(undefined, "TypeError")
      return await this.dispatch(target, args[0], node)
    }
    const type = String(asPrimitive(args[0], node))
    const callback = args[1]
    const options = listenerOptions(args[2])
    const prior = target.listeners.get(type) ?? []
    const index = prior.findIndex((listener) => listener.callback === callback && listener.capture === options.capture && !listener.property)
    if (key === "removeEventListener") {
      if (index >= 0) prior.splice(index, 1)
      return undefined
    }
    if (callback instanceof RecordValue && !isCallable(callback.fields.get("handleEvent")))
      throw new Boundary("An event-listener object needs a modeled handleEvent function.", node)
    if (index === -1 && (isCallable(callback) || callback instanceof RecordValue) && !options.signal?.aborted) {
      prior.push({ ...options, property: false, callback })
      target.listeners.set(type, prior)
    }
    return undefined
  }

  async dispatch(receiver: EventTargetValue, event: EventValue, node: Node): Promise<boolean> {
    if (event.dispatching || event.event === "") throw new JavaScriptThrow(undefined, "InvalidStateError")
    event.target = receiver
    event.dispatching = true
    const parents = this.parents(receiver)
    const visit = async (target: EventTargetValue, capture: boolean): Promise<void> => {
      if (event.immediate) return
      const list = target.listeners.get(event.event)
      if (!list) return
      const snapshot = [...list]
      event.current = target
      for (const listener of snapshot) {
        if (event.immediate) break
        if (!list.includes(listener) || listener.capture !== capture || listener.signal?.aborted) continue
        if (listener.once) list.splice(list.indexOf(listener), 1)
        event.passive = listener.passive
        try {
          const callback = listener.callback
          const result = await this.vm().invoke(
            callback instanceof RecordValue ? callback.fields.get("handleEvent") : callback,
            [event],
            node,
            callback instanceof RecordValue ? callback : target
          )
          if (listener.property && result === false && event.cancelable && !("jsx" in listener)) event.cancelled = true
        } catch (error) {
          if (!(error instanceof JavaScriptThrow)) throw error
        }
      }
    }
    try {
      await this.vm().schedule.within({ ...this.vm().schedule.context, event }, async () => {
        for (const target of parents.slice().reverse()) {
          if (event.stopped) break
          await visit(target, true)
        }
        if (!event.stopped) {
          await visit(receiver, true)
          await visit(receiver, false)
        }
        if (event.bubbles) {
          for (const parent of parents) {
            if (event.stopped) break
            await visit(parent, false)
          }
        }
      })
    } finally {
      event.current = null
      event.passive = false
      event.stopped = false
      event.immediate = false
      event.dispatching = false
    }
    return !event.cancelled
  }

  read(event: EventValue, key: string): { value: Value } | undefined {
    switch (key) {
      case "type":
        return { value: event.event }
      case "target":
        return { value: event.target }
      case "currentTarget":
        return { value: event.current }
      case "defaultPrevented":
        return { value: event.cancelled }
      case "cancelable":
        return { value: event.cancelable }
      case "bubbles":
        return { value: event.bubbles }
      case "preventDefault":
      case "stopImmediatePropagation":
      case "stopPropagation":
        return {
          value: new Native(`Event.${key}`, async (_args, _node, self) => {
            if (self !== event) throw new JavaScriptThrow(undefined, "TypeError")
            if (key === "preventDefault") {
              if (event.cancelable && !event.passive) event.cancelled = true
            } else {
              event.stopped = true
              if (key === "stopImmediatePropagation") event.immediate = true
            }
            return undefined
          }),
        }
      default:
        return event.fields.has(key) ? { value: event.fields.get(key) } : undefined
    }
  }
}
