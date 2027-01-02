import type { Node } from "../../../lang/ts"
import { Opaque } from "./model"
import { Builtin, Closure, RecordValue, ScriptThrow, isScalar, prop, scalar, string, truth, undef, type Run, type Value } from "./values"
import { unhandled, type Frame, type Unhandled, type Vm } from "./vm"

interface Listener {
  readonly callback: Value
  readonly once: boolean
  readonly capture: boolean
  readonly order: number
}

export class EventTargetValue extends RecordValue {
  readonly listeners = new Map<string, Listener[]>()
  readonly handlerOrder = new Map<string, number>()
  private position = 0

  nextOrder(): number {
    return this.position++
  }

  override setProperty(key: string, value: Value): void {
    if (key.startsWith("on")) {
      if (value instanceof Builtin || value instanceof Closure) {
        if (!this.handlerOrder.has(key)) this.handlerOrder.set(key, this.nextOrder())
      } else this.handlerOrder.delete(key)
    }
    super.setProperty(key, value)
  }

  has(type: string): boolean {
    return this.properties.has("on" + type) || (this.listeners.get(type)?.length ?? 0) > 0
  }
}

class HostEvent extends RecordValue {
  prevented = false
  stopped = false

  constructor(readonly cancelable: boolean) {
    super("Event")
  }
}

export const eventGet = (target: Value, key: string): Value | Unhandled => {
  if (target instanceof EventTargetValue && (key === "addEventListener" || key === "removeEventListener")) return new Builtin("event-target." + key, target)
  if (target instanceof HostEvent) {
    if (key === "defaultPrevented") return scalar(target.prevented)
    if (["preventDefault", "stopImmediatePropagation", "stopPropagation"].includes(key)) return new Builtin("event." + key, target)
  }
  return unhandled
}

export const eventCall = (target: Builtin, receiver: Value, args: readonly Value[], node: Node, vm: Vm): Value | Unhandled => {
  if (target.name.startsWith("event-target.")) {
    if (target.receiver !== receiver || !(receiver instanceof EventTargetValue)) throw new ScriptThrow(undefined, "TypeError", "Illegal EventTarget method invocation")
    const type = string(args[0] ?? undef, node)
    const callback = args[1] ?? undef
    if (isScalar(callback) && callback.raw == null) return undef
    if (!vm.callable(callback)) throw new Opaque(node, "An event listener object needs handleEvent dispatch.")
    const options = args[2] ?? undef
    if (options instanceof RecordValue) {
      const signal = prop(options, "signal")
      if (!(isScalar(signal) && signal.raw === undefined)) throw new Opaque(node, "Event listener removal depends on an AbortSignal.")
    }
    const capture = options instanceof RecordValue ? truth(prop(options, "capture"), node) : truth(options, node)
    const listeners = receiver.listeners.get(type) ?? []
    const existing = listeners.findIndex((listener) => listener.callback === callback && listener.capture === capture)
    if (target.name === "event-target.removeEventListener") {
      if (existing !== -1) listeners.splice(existing, 1)
    } else if (existing === -1) listeners.push({ callback, capture, once: truth(prop(options, "once"), node), order: receiver.nextOrder() })
    receiver.listeners.set(type, listeners)
    return undef
  }
  if (target.name.startsWith("event.") && receiver instanceof HostEvent) {
    if (target.name === "event.preventDefault" && receiver.cancelable) receiver.prevented = true
    if (target.name === "event.stopImmediatePropagation") receiver.stopped = true
    return undef
  }
  return unhandled
}

export interface EventResult {
  readonly prevented: boolean
  readonly errors: readonly ScriptThrow[]
}

export const dispatch = async function* (
  vm: Vm,
  target: EventTargetValue,
  type: string,
  frame: Frame,
  node: Node,
  data: Readonly<Record<string, Value>> = {},
  cancelable = false
): Run<EventResult> {
  const event = new HostEvent(cancelable)
  const fields = { type: scalar(type), target, currentTarget: target, cancelable: scalar(cancelable), ...data }
  for (const [key, value] of Object.entries(fields)) event.properties.set(key, value)
  const errors: ScriptThrow[] = []
  const listeners = target.listeners.get(type) ?? []
  const handler = target.properties.get("on" + type)
  const property = handler !== undefined && vm.callable(handler) ? { callback: handler, once: false, capture: false, order: target.handlerOrder.get("on" + type) ?? -1 } : undefined
  const ordered = [...listeners, ...(property === undefined ? [] : [property])]
  ordered.sort((a, b) => Number(b.capture) - Number(a.capture) || a.order - b.order)
  for (const entry of ordered) {
    if (event.stopped) break
    if (entry !== property) {
      const index = listeners.indexOf(entry)
      if (index === -1) continue
      if (entry.once) listeners.splice(index, 1)
    }
    try {
      yield* vm.invoke(entry.callback, [event], target, node, frame)
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      errors.push(error)
    }
  }
  event.properties.set("currentTarget", scalar(null))
  return { prevented: event.prevented, errors }
}
