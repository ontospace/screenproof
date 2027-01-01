import type { Node } from "../../../lang/ts"
import {
  EMITTER,
  RuntimeThrow,
  callable,
  constructor,
  isRef,
  seq,
  textOf,
  type Callable,
  type Code,
  type EmitterState,
  type Listener,
  type ListenerOp,
  type Ref,
  type StreamState,
  type Value,
} from "./model"
import { describe, type Runtime } from "./runtime"
import { invokePromise } from "./promise-api"
import { newPromise, settle } from "./scheduler"
import type { Vm } from "./vm"

export const emitter = (r: Runtime, transport: EmitterState["transport"], stream?: StreamState, captureRejections = false): Ref =>
  r.alloc("emitter", {
    emitter: { transport, listeners: [], ended: false, destroyed: false, captureRejections, pipeLinks: [], incoming: [] },
    ...(stream === undefined ? {} : { stream }),
  })

export const targetEmitter = (r: Runtime, value: Value, node: Node): Ref => {
  if (isRef(value) && r.object(value).emitter !== undefined) return value
  return r.unsupported(node, "The emitter receiver does not have a resolved Node EventEmitter identity.")
}

const listeners = (r: Runtime, ref: Ref): Listener[] => r.object(ref).emitter!.listeners

const removed = (r: Runtime, ref: Ref, listener: Listener): void => {
  const list = listeners(r, ref)
  const index = list.findIndex((entry) => entry.ticket === listener.ticket)
  if (index >= 0) list.splice(index, 1)
}

const consume = async function* (vm: Vm, ref: Ref, listener: Listener, node: Node): Code<void> {
  const r = vm.runtime
  removed(r, ref, listener)
  r.consumedListeners.add(listener.ticket)
  r.listenerOps.push({ kind: "Consume", ticket: listener.ticket })
  if (listeners(r, ref).some((entry) => entry.event === "removeListener")) yield* emit(vm, ref, "removeListener", [listener.event, listener.callback], node)
}

export const attach = async function* (vm: Vm, ref: Ref, name: string, callback: Callable, node: Node, once = false, prepend = false, internal = false): Code<Ref> {
  const r = vm.runtime
  const list = listeners(r, ref)
  if (list.some((entry) => entry.event === "newListener")) yield* emit(vm, ref, "newListener", [name, callback], node)
  const ticket = r.id()
  const listener: Listener = { event: name, callback, once, ticket, source: node, intended: r.capture(callback) }
  if (prepend) list.unshift(listener)
  else list.push(listener)
  const site = internal ? 0 : r.sourceId(node)
  if (!internal) r.listenerSites.set(site, node)
  r.listenerOps.push({
    kind: "Attach",
    emitter: ref.id,
    event: r.symbol("event:" + name),
    callback: r.identity(callback),
    once,
    prepend,
    site,
    ticket,
  })
  r.record(node, once ? "attach once" : "attach listener", { emitter: ref.id, event: name, callback: r.identity(callback), ticket })
  return ref
}

const detach = async function* (vm: Vm, ref: Ref, name: string, callback: Callable, node: Node): Code<void> {
  const r = vm.runtime
  const list = listeners(r, ref)
  const last = list.findLast((entry) => entry.event === name && vm.equal(entry.callback, callback))
  if (last !== undefined) removed(r, ref, last)
  r.listenerOps.push({ kind: "Detach", emitter: ref.id, event: r.symbol("event:" + name), callback: r.identity(callback) })
  r.record(node, "detach listener", { emitter: ref.id, event: name, callback: r.identity(callback) })
  if (last !== undefined && list.some((entry) => entry.event === "removeListener")) yield* emit(vm, ref, "removeListener", [name, callback], node)
}

export const emit = async function* (vm: Vm, ref: Ref, name: string, args: readonly Value[], node: Node): Code<boolean> {
  const r = vm.runtime
  const entry = r.object(ref).emitter!
  const subscribers = entry.listeners.filter((listener) => listener.event === name)
  if (name === "error") {
    const value = args[0]
    for (const link of [...entry.pipeLinks, ...entry.incoming])
      if (link.active) {
        const other = link.source.id === ref.id ? link.destination.id : link.source.id
        r.pipeFaults.push({ link, endpoint: ref.id, other, offset: r.pipeOps.length })
        r.pipeOps.push({ kind: "PipeFailure", endpoint: ref.id, error: r.identity(value) })
      }
    for (const link of entry.incoming) if (link.active && !link.pipeline) link.active = false
    const thrown = isRef(value) && r.object(value).tag === "error" ? value : r.error("Unhandled EventEmitter error")
    const failure = { target: ref, origin: node, thrown, operations: r.listenerOps.slice(), errorEvent: r.symbol("event:error") }
    r.emitterFailures.push(failure)
    r.record(node, "emit error", { emitter: ref.id, error: describe(value), listeners: subscribers.map((sub) => r.identity(sub.callback)) })
    if (subscribers.length === 0) throw new RuntimeThrow(thrown)
  } else r.record(node, "emit", { emitter: ref.id, event: name, listeners: subscribers.length })

  for (const listener of subscribers) {
    if (listener.once) {
      if (r.consumedListeners.has(listener.ticket)) continue
      yield* consume(vm, ref, listener, node)
    }
    const intended = r.intended
    r.intended = new Map([...intended, ...listener.intended])
    try {
      const returned = yield* vm.invoke(listener.callback, args, ref, node)
      if (entry.captureRejections && isRef(returned)) {
        if (r.object(returned).promise !== undefined) {
          const forward = r.internal("internal captureRejections", [ref], (values) => {
            const failed = r.internal("internal captured emitter rejection", [ref, values[0]], async function* () {
              const prior = entry.captureRejections
              entry.captureRejections = false
              try {
                yield* emit(vm, ref, "error", [values[0]], node)
              } finally {
                entry.captureRejections = prior
              }
              return undefined
            })
            r.enqueue("NextTick", failed, [], node)
            return undefined
          })
          invokePromise(vm, returned, "then", [undefined, forward], node)
        } else if (callable(vm.get(returned, "then", node))) return r.unsupported(node, "EventEmitter captureRejections needs the custom thenable's resolution semantics.")
      }
    } finally {
      r.intended = intended
    }
  }
  return subscribers.length > 0
}

export const eventPromise = async function* (vm: Vm, ref: Ref, name: string, node: Node): Code<Ref> {
  const r = vm.runtime
  const result = newPromise(r)
  const stores = r.stores
  const expected = r.intended
  const onError = r.internal("internal once error", [ref, result], async function* (args) {
    yield* detach(vm, ref, name, onEvent, node)
    if (isRef(args[0])) r.handledErrors.add(args[0].id)
    settle(r, result, "rejected", args[0])
    return undefined
  })
  const onEvent = r.internal("internal once completion", [ref, result], async function* (args) {
    if (name !== "error") yield* detach(vm, ref, "error", onError, node)
    settle(r, result, "resolved", r.alloc("array", { items: [...args] }))
    return undefined
  })
  yield* attach(vm, ref, name, onEvent, node, true, false, true)
  if (name !== "error") yield* attach(vm, ref, "error", onError, node, true, false, true)
  r.stores = stores
  r.intended = expected
  return result
}

export const emitterMethods = new Set([
  "on",
  "once",
  "addListener",
  "off",
  "removeListener",
  "removeAllListeners",
  "prependListener",
  "prependOnceListener",
  "emit",
  "listeners",
  "listenerCount",
  "eventNames",
  "setMaxListeners",
  "getMaxListeners",
])

export const invokeEmitter = async function* (vm: Vm, ref: Ref, method: string, args: readonly Value[], node: Node): Code<Value> {
  const r = vm.runtime
  const event = textOf(args[0])
  const list = listeners(r, ref)
  if (method === "getMaxListeners") return r.object(ref).fields.get("maxListeners") ?? 10
  if (method === "setMaxListeners") {
    if (typeof args[0] !== "number" || args[0] < 0 || Number.isNaN(args[0])) throw new RuntimeThrow(r.error("Invalid max listeners"))
    r.object(ref).fields.set("maxListeners", args[0])
    return ref
  }
  if (method === "eventNames") return r.alloc("array", { items: [...new Set(list.map((entry) => entry.event))] })
  if (method === "removeAllListeners") {
    if (args.length > 0 && event === undefined) return r.unsupported(node, "This event name is not a modeled string.")
    const meta = list.some((entry) => entry.event === "removeListener")
    if (meta) {
      const removing = list.filter((entry) => event === undefined || entry.event === event)
      for (const sub of removing.reverse()) if (sub.event !== "removeListener") yield* detach(vm, ref, sub.event, sub.callback, node)
      for (const sub of removing) if (sub.event === "removeListener") yield* detach(vm, ref, sub.event, sub.callback, node)
    } else {
      for (let index = list.length - 1; index >= 0; index--) if (event === undefined || list[index]!.event === event) list.splice(index, 1)
      r.listenerOps.push({ kind: "Clear", emitter: ref.id, event: event === undefined ? -1 : r.symbol("event:" + event) })
    }
    r.record(node, "clear listeners", { emitter: ref.id, event })
    return ref
  }
  if (event === undefined) return r.unsupported(node, "This event name is not a modeled string.")
  if (method === "emit") return yield* emit(vm, ref, event, args.slice(1), node)
  if (method === "listenerCount") return list.filter((entry) => entry.event === event && (args[1] === undefined || vm.equal(args[1], entry.callback))).length
  if (method === "listeners") return r.alloc("array", { items: list.filter((entry) => entry.event === event).map((entry) => entry.callback) })
  const callback = args[1]
  if (!callable(callback)) throw new RuntimeThrow(r.error("The listener is not a function"))
  if (method === "off" || method === "removeListener") {
    yield* detach(vm, ref, event, callback, node)
    return ref
  }
  return yield* attach(vm, ref, event, callback, node, method === "once" || method === "prependOnceListener", method.startsWith("prepend"))
}

const encodeListenerOp = (op: ListenerOp): string => {
  switch (op.kind) {
    case "Attach":
      return constructor(op.kind, op.emitter, op.event, op.callback, op.once, op.prepend, op.site, op.ticket)
    case "Detach":
      return constructor(op.kind, op.emitter, op.event, op.callback)
    case "Clear":
      return constructor(op.kind, op.emitter, op.event)
    case "Consume":
      return constructor(op.kind, op.ticket)
  }
}

const onlyEmitter = (ops: readonly ListenerOp[], emitterId: number): ListenerOp[] => {
  const attached = new Set(ops.flatMap((op) => (op.kind === "Attach" && op.emitter === emitterId ? [op.ticket] : [])))
  return ops.filter((op) => (op.kind === "Consume" ? attached.has(op.ticket) : op.emitter === emitterId))
}

export const finishEmitter = (r: Runtime, base: number, split: number, firstHeapLimit: number): void => {
  if (!r.enabled.has(EMITTER)) return
  for (const fault of r.emitterFailures) {
    const operations = onlyEmitter(fault.operations, fault.target.id)
    const caught = isRef(fault.thrown) && r.handledErrors.has(fault.thrown.id) && !r.escapedErrors.has(fault.thrown.id)
    r.observe(
      EMITTER,
      fault.origin,
      "emitted error",
      "The emitted error has a listener on the same emitter or a local exception handler.",
      "The emitter can deliver an error with no listener or exception handler.",
      constructor("HandlesError", seq(operations.map(encodeListenerOp)), fault.target.id, fault.errorEvent, !caught),
      { emitter: fault.target.id, event: "error", eventId: fault.errorEvent, operations, caught }
    )
  }
  if (split < base) return
  const siteTargets = new Map<string, { emitterId: number; siteId: number }>()
  for (const op of r.listenerOps.slice(base))
    if (op.kind === "Attach" && op.site > 0 && op.emitter < firstHeapLimit) siteTargets.set(op.site + ":" + op.emitter, { emitterId: op.emitter, siteId: op.site })
  for (const { emitterId, siteId } of siteTargets.values()) {
    const relevant = new Set(onlyEmitter(r.listenerOps, emitterId))
    const projected = (a: number, b?: number): ListenerOp[] => r.listenerOps.slice(a, b).filter((op) => relevant.has(op))
    const baseline = projected(0, base)
    const first = projected(base, split)
    const second = projected(split)
    r.observe(
      EMITTER,
      r.listenerSites.get(siteId)!,
      "persistent listeners over two requests",
      "Two modeled requests do not both leave an additional listener from this registration on the same persistent emitter.",
      "Two requests leave successively more listeners from this registration on the same persistent emitter.",
      constructor("NoRepeatedListenerGrowth", emitterId, siteId, seq(baseline.map(encodeListenerOp)), seq(first.map(encodeListenerOp)), seq(second.map(encodeListenerOp))),
      { emitter: emitterId, registration: siteId, baseline, first, second, requests: 2 }
    )
  }
}
