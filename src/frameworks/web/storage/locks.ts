import type { Node } from "../../../lang/ts"
import { SignalValue } from "./abort"
import { LOCK, Opaque, seq, siteOf, type Projection } from "./model"
import type { Scheduler } from "./scheduler"
import { Builtin, Future, ListValue, RecordValue, ScriptThrow, isScalar, prop, scalar, string, truth, undef, type Completion, type Realm, type Run, type Value } from "./values"
import { unhandled, type Frame, type Unhandled, type Vm } from "./vm"

type LockMode = "Exclusive" | "Shared"

interface LockRequest {
  readonly id: number
  readonly name: string
  readonly mode: LockMode
  readonly frame: Frame
  readonly callback: Value
  readonly promise: Future
  readonly node: Node
  readonly ifAvailable: boolean
  readonly steal: boolean
  readonly signal?: SignalValue
  readonly abort: (reason: Value) => void
  state: "Submitted" | "Queued" | "Granted" | "Released" | "Stolen" | "Unavailable" | "Cancelled"
  waiting?: Future
}

const conflict = (a: LockRequest, b: LockRequest): boolean => a.name === b.name && (a.mode === "Exclusive" || b.mode === "Exclusive")

export class WebLocks {
  readonly api = new RecordValue("LockManager")
  readonly requests: LockRequest[] = []
  private readonly nameIds = new Map<string, number>()
  private readonly queues = new Map<string, LockRequest[]>()
  private manager?: Realm

  constructor(readonly schedule: Scheduler) {}

  get(receiver: Value, key: string): Value | Unhandled {
    if (receiver === this.api && (key === "request" || key === "query")) return new Builtin("locks." + key, receiver)
    return unhandled
  }

  call(method: Builtin, receiver: Value, args: readonly Value[], node: Node, frame: Frame, vm: Vm): Value | Unhandled {
    if (!method.name.startsWith("locks.")) return unhandled
    if (receiver !== this.api) throw new ScriptThrow(undefined, "TypeError", "Illegal LockManager invocation")
    this.manager ??= { ...frame.realm, agent: this.schedule.addAgent() }
    const promise = new Future()
    if (method.name === "locks.query") {
      this.managerTask("Snapshot Web Lock manager", () => this.schedule.resolve(promise, this.snapshot()))
      return promise
    }
    const name = string(args[0] ?? undef, node)
    const options = args.length >= 3 ? (args[1] ?? undef) : undef
    const cb = args[args.length >= 3 ? 2 : 1] ?? undef
    if (!vm.callable(cb)) throw new ScriptThrow(undefined, "TypeError", "Web Locks needs a callable callback")
    const modeValue = prop(options, "mode")
    const mode = isScalar(modeValue) && modeValue.raw === undefined ? "exclusive" : string(modeValue, node)
    const ifAvailable = truth(prop(options, "ifAvailable"), node)
    const steal = truth(prop(options, "steal"), node)
    const signal = prop(options, "signal")
    if (!(signal instanceof SignalValue) && !(isScalar(signal) && signal.raw === undefined))
      throw new Opaque(node, "A Web Lock signal must be a resolved native AbortSignal.", LOCK)
    if (mode !== "exclusive" && mode !== "shared") throw new ScriptThrow(undefined, "TypeError", "Invalid Web Lock mode")
    if (name.startsWith("-") || (steal && (ifAvailable || mode === "shared")) || (signal instanceof SignalValue && (ifAvailable || steal))) {
      this.schedule.settle(promise, { ok: false, error: new ScriptThrow(undefined, "NotSupportedError", "Invalid Web Lock request options") })
      return promise
    }
    if (signal instanceof SignalValue && signal.reason !== undefined) {
      this.schedule.settle(promise, { ok: false, error: new ScriptThrow(signal.reason) })
      return promise
    }
    const request: LockRequest = {
      id: this.requests.length + 1,
      name,
      mode: mode === "exclusive" ? "Exclusive" : "Shared",
      frame,
      callback: cb,
      promise,
      node,
      ifAvailable,
      steal,
      signal: signal instanceof SignalValue ? signal : undefined,
      state: "Submitted",
      abort: (reason) => this.managerTask("Abort queued Web Lock request", () => this.abort(request, reason, vm)),
    }
    request.signal?.changes.add(request.abort)
    this.requests.push(request)
    this.schedule.note("Submit Web Lock request", node, { request: request.id, name, mode, ifAvailable, steal })
    this.managerTask("Queue Web Lock request", () => this.enqueue(request, vm))
    return promise
  }

  private managerTask(label: string, run: () => void): void {
    this.schedule.task(this.manager!, label, "lock-manager", run)
  }

  private queue(name: string): LockRequest[] {
    const queue = this.queues.get(name) ?? []
    this.queues.set(name, queue)
    return queue
  }

  private holders(request: LockRequest): LockRequest[] {
    return this.requests.filter((other) => other.state === "Granted" && conflict(request, other))
  }

  private enqueue(request: LockRequest, vm: Vm): void {
    const queue = this.queue(request.name)
    if (request.state === "Cancelled") return
    if (request.steal) {
      for (const holder of this.holders(request)) {
        holder.state = "Stolen"
        this.schedule.settle(holder.promise, { ok: false, error: new ScriptThrow(undefined, "AbortError", "A later request stole the lock") })
        this.schedule.note("Steal held Web Lock", request.node, { released: holder.id, request: request.id, name: request.name })
      }
      queue.unshift(request)
    } else if (request.ifAvailable && (queue.length > 0 || this.holders(request).length > 0)) {
      request.state = "Unavailable"
      this.callback(request, vm, scalar(null))
      return
    } else queue.push(request)
    request.state = "Queued"
    this.process(request.name, vm)
  }

  private process(name: string, vm: Vm): void {
    const queue = this.queue(name)
    let request = queue[0]
    while (request !== undefined && this.holders(request).length === 0) {
      queue.shift()
      request.state = "Granted"
      const resource = new RecordValue("Lock")
      resource.properties.set("name", scalar(request.name))
      resource.properties.set("mode", scalar(request.mode === "Exclusive" ? "exclusive" : "shared"))
      this.schedule.note("Acquire Web Lock", request.node, { request: request.id, name: request.name })
      this.callback(request, vm, resource)
      request = queue[0]
    }
  }

  private callback(request: LockRequest, vm: Vm, resource: Value): void {
    this.schedule.task(request.frame.realm, "Run Web Lock callback", "lock-callback", () => this.invoke(request, vm, resource))
  }

  private async *invoke(request: LockRequest, vm: Vm, resource: Value): Run<void> {
    if (request.signal?.reason !== undefined) {
      this.release(request, { ok: false, error: new ScriptThrow(request.signal.reason) }, vm)
      return
    }
    request.signal?.changes.delete(request.abort)
    try {
      const value = yield* vm.invoke(request.callback, [resource], undef, request.node, request.frame)
      if (value instanceof Future) {
        request.waiting = value
        this.schedule.observe(value, (completion) => this.release(request, completion, vm))
      } else {
        if (value instanceof RecordValue && value.properties.has("then")) throw new Opaque(request.node, "A lock callback returns a custom thenable.", LOCK)
        this.release(request, { ok: true, value }, vm)
      }
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      this.release(request, { ok: false, error }, vm)
    }
  }

  private abort(request: LockRequest, reason: Value, vm: Vm): void {
    if (request.state === "Submitted" || request.state === "Queued") {
      const queue = this.queue(request.name)
      const index = queue.indexOf(request)
      if (index !== -1) queue.splice(index, 1)
      request.state = "Cancelled"
      this.process(request.name, vm)
    }
    this.schedule.settle(request.promise, { ok: false, error: new ScriptThrow(reason) })
  }

  private release(request: LockRequest, completion: Completion, vm: Vm): void {
    this.managerTask("Release Web Lock", () => {
      if (request.state === "Stolen" || request.state === "Cancelled") return
      request.state = "Released"
      this.schedule.note("Release Web Lock", request.node, { request: request.id, name: request.name })
      this.process(request.name, vm)
      this.schedule.settle(request.promise, completion)
    })
  }

  private snapshot(): RecordValue {
    const info = (request: LockRequest): RecordValue => {
      const item = new RecordValue()
      item.properties.set("name", scalar(request.name))
      item.properties.set("mode", scalar(request.mode === "Exclusive" ? "exclusive" : "shared"))
      item.properties.set("clientId", scalar(String(request.frame.realm.id)))
      return item
    }
    const snapshot = new RecordValue()
    const held = this.requests.filter((item) => item.state === "Granted")
    const pending = [...this.queues.values()].flat()
    if (held.length > 1 || this.queues.size > 1) throw new Opaque(this.requests[0]!.node, "The browser does not define Web Locks query ordering across resources.", LOCK)
    snapshot.properties.set("held", new ListValue(held.map(info)))
    snapshot.properties.set("pending", new ListValue(pending.map(info)))
    return snapshot
  }

  private nameId(name: string): number {
    const existing = this.nameIds.get(name)
    if (existing !== undefined) return existing
    const id = this.nameIds.size + 1
    this.nameIds.set(name, id)
    return id
  }

  projections(): Projection[] {
    const live = this.requests.filter((request) => request.state === "Granted" || request.state === "Queued" || request.state === "Unavailable")
    const dependencies = (future: Future | undefined): Set<Future> => {
      const found = new Set<Future>()
      const visit = (value: Future): void => {
        if (found.has(value) || value.completion !== undefined) return
        found.add(value)
        for (const item of value.dependencies) visit(item)
      }
      if (future !== undefined) visit(future)
      return found
    }
    const waits: { readonly holding: number; readonly waitingFor: number }[] = []
    for (const request of live) {
      if (request.state !== "Granted" && request.state !== "Unavailable") continue
      const blocked = dependencies(request.waiting)
      for (const other of live) if (blocked.has(other.promise)) waits.push({ holding: request.id, waitingFor: other.id })
    }
    const requests = seq(live.map((item) => `LockRequest(${item.id}, ${this.nameId(item.name)}, ${item.mode}, ${item.state}, ${this.queue(item.name).indexOf(item)})`))
    const edges = seq(waits.map((dependency) => `PromiseWait(${dependency.holding}, ${dependency.waitingFor})`))
    const facts = live.map((item) => {
      const queue = this.queue(item.name)
      return {
        id: item.id,
        site: siteOf(item.node),
        name: item.name,
        mode: item.mode,
        context: item.frame.realm.id,
        state: item.state,
        earlierRequests: queue.slice(0, Math.max(0, queue.indexOf(item))).map((ahead) => ahead.id),
        conflicts: this.holders(item)
          .filter((owner) => owner !== item)
          .map((owner) => owner.id),
      }
    })
    return this.requests.map((item) => ({
      rule: LOCK,
      site: siteOf(item.node),
      property: "This request is not part of a cycle of retained locks and pending callback promises.",
      violation: "This Web Lock request participates in a deadlock between queued acquisitions and callbacks that retain locks while waiting.",
      formula: `RequestDoesNotDeadlock(${item.id}, ${requests}, ${edges})`,
      witness: { request: item.id, pending: facts, callbackDependencies: waits },
    }))
  }
}
