import { runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { JavaScriptThrow, RecordValue, type Value } from "../nav/values"
import { ABORT, seq, term, type Member } from "./model"
import type { FetchHost } from "./host"

interface SignalStamp {
  readonly signal: number
  readonly step: number
  readonly time: number
}
interface Handler {
  readonly node: Node
  readonly callback: Value
  readonly id: number
  readonly target: SignalValue
  readonly once: boolean
  readonly capture: boolean
  readonly cleanup: (() => void) | undefined
}
type ListenerEvent = { readonly op: "Listen" | "Remove" | "Invoke"; readonly handler: Handler }
interface WorkStamp {
  readonly site: Node
  readonly op: "Attempt" | "Commit"
  readonly step: number
  readonly time: number
  readonly previous: number
  readonly target: string
}
interface WorkFlow {
  readonly signal: SignalValue
  readonly requests: Map<string, number>
  readonly work: WorkStamp[]
}
export class SignalValue extends RecordValue {
  readonly dependencies = new Set<SignalValue>()
  readonly algorithms = new Set<() => void>()
  readonly listeners: Handler[] = []
  readonly events: ListenerEvent[] = []
  readonly origins: readonly SignalValue[]
  reason: Value
  stamp: SignalStamp | undefined
  outlives = false

  constructor(
    readonly id: number,
    origins: readonly SignalValue[] = [],
    readonly dependent = false
  ) {
    super("AbortSignal")
    this.origins = origins
  }
}

class AbortEventValue extends RecordValue {
  stop = false
  immediate = false
  constructor(target: SignalValue) {
    super("Event")
    this.fields.set("type", "abort")
    this.fields.set("target", target)
    this.fields.set("currentTarget", target)
    this.fields.set("bubbles", false)
  }
}

export class ControllerValue extends RecordValue {
  constructor(readonly signal: SignalValue) {
    super("AbortController")
  }
}

const key = (handler: Handler): string => term("Listener", handler.target.id, handler.id, handler.capture)
const listenerEvent = ({ op, handler }: ListenerEvent): string => (op === "Remove" ? term(op, key(handler)) : term(op, key(handler), handler.once))

export class AbortModel {
  readonly signals: SignalValue[] = []
  readonly workflows = new Map<string, Map<SignalValue, WorkFlow>>()
  readonly marks: SignalStamp[] = []
  private order = 0
  constructor(readonly host: FetchHost) {}

  signal(origins: readonly SignalValue[] = [], dependent = false): SignalValue {
    const signal = new SignalValue(this.host.id(), origins, dependent)
    this.signals.push(signal)
    return signal
  }

  async dependent(parts: readonly SignalValue[], site: Node): Promise<SignalValue> {
    const source = [...new Set(parts.flatMap((signal) => (signal.dependent ? signal.origins : [signal])))]
    if (source.length > 32) throw new Boundary("The source signal graph exceeds 32 roots.", site)
    const signal = this.signal(source, true)
    const already = parts.find((part) => part.stamp !== undefined)
    if (already !== undefined) await this.abort(signal, already.reason, site)
    else for (const root of source) root.dependencies.add(signal)
    return signal
  }

  timeout(input: Value, site: Node): SignalValue {
    if (input === undefined) throw runtimeThrow("TypeError")
    const delay = Math.trunc(this.host.number(input, site))
    if (!Number.isFinite(delay) || delay < 0 || delay >= 2 ** 64) throw runtimeThrow("TypeError")
    if (!Number.isSafeInteger(delay) || delay > 2147483647) throw new Boundary("The AbortSignal timeout exceeds the bounded Web IDL timer range.", site)
    const signal = this.signal()
    const reason = new RecordValue("DOMException")
    reason.fields.set("name", "TimeoutError")
    this.host.schedule.task("abort-timeout", delay, `abort timeout signal ${signal.id}`, async () => await this.abort(signal, reason, site))
    return signal
  }

  async any(input: Value, site: Node): Promise<SignalValue> {
    if (!Array.isArray(input) || !input.every((value) => value instanceof SignalValue)) throw runtimeThrow("TypeError")
    return await this.dependent(input, site)
  }

  read(receiver: Value, key: string): Member {
    const { host } = this
    if (receiver instanceof AbortEventValue && (key === "stopPropagation" || key === "stopImmediatePropagation")) {
      return {
        value: host.method(receiver, key, async () => {
          receiver.stop = true
          if (key === "stopImmediatePropagation") receiver.immediate = true
          return undefined
        }),
      }
    }
    if (receiver instanceof ControllerValue) {
      if (key === "signal") return { value: receiver.signal }
      if (key === "abort") return { value: host.method(receiver, key, async ([reason], site) => await this.abort(receiver.signal, reason, site)) }
    }
    if (!(receiver instanceof SignalValue)) return undefined
    if (key === "aborted") return { value: receiver.stamp !== undefined }
    if (key === "reason") return { value: receiver.reason }
    if (key === "throwIfAborted")
      return {
        value: host.method(receiver, key, async () => {
          if (receiver.stamp !== undefined) throw new JavaScriptThrow(receiver.reason, "AbortError")
          return undefined
        }),
      }
    if (key === "addEventListener" || key === "removeEventListener")
      return {
        value: host.method(receiver, key, async ([event, callback, options], site) => await this.listen(receiver, key, event, callback, options, site)),
      }
    return undefined
  }

  async abort(signal: SignalValue, reason: Value, site: Node): Promise<undefined> {
    if (signal.stamp !== undefined) return undefined
    let actual = reason
    if (actual === undefined) {
      actual = new RecordValue("DOMException")
      actual.fields.set("name", "AbortError")
    }
    const batch = [signal, ...signal.dependencies].filter((entry) => entry.stamp === undefined)
    const step = ++this.order
    for (const entry of batch) {
      entry.stamp = { signal: entry.id, step, time: this.host.schedule.now }
      entry.reason = actual
      this.marks.push(entry.stamp)
    }
    for (const entry of batch) {
      for (const algorithm of entry.algorithms) algorithm()
      entry.algorithms.clear()
      const event = new AbortEventValue(entry)
      for (const capture of [true, false]) {
        if (event.stop) break
        const snapshot = entry.listeners.slice()
        for (const listener of snapshot) {
          if (event.immediate) break
          if (listener.capture === capture && entry.listeners.includes(listener)) await this.fire(listener, event, site)
        }
      }
      event.fields.set("currentTarget", null)
    }
    return undefined
  }

  private async listen(target: SignalValue, op: string, event: Value, callback: Value, options: Value, site: Node): Promise<undefined> {
    const { host } = this
    if (event !== "abort" || callback == null) return undefined
    if (typeof callback !== "object") throw runtimeThrow("TypeError")
    const capture = typeof options === "boolean" ? options : host.vm.truth(await host.field(options, "capture", site), site)
    const current = target.listeners.find((handler) => handler.callback === callback && handler.capture === capture)
    if (op === "removeEventListener") {
      if (current !== undefined) this.remove(current)
      return undefined
    }
    if (current !== undefined) return undefined
    const removal = await host.field(options, "signal", site)
    if (removal != null && !(removal instanceof SignalValue)) throw runtimeThrow("TypeError")
    if (removal?.stamp !== undefined) return undefined
    const once = host.vm.truth(await host.field(options, "once", site), site)
    const cleanup = removal === undefined || removal === null ? undefined : () => removal.algorithms.delete(abortRemove)
    const handler: Handler = { node: site, callback, id: host.identity(callback), target, once, capture, cleanup }
    const abortRemove = (): void => this.remove(handler)
    removal?.algorithms.add(abortRemove)
    target.listeners.push(handler)
    target.events.push({ op: "Listen", handler })
    return undefined
  }

  private remove(handler: Handler): void {
    const list = handler.target.listeners
    const index = list.indexOf(handler)
    if (index < 0) return
    list.splice(index, 1)
    handler.cleanup?.()
    handler.target.events.push({ op: "Remove", handler })
  }

  private async fire(handler: Handler, event: AbortEventValue, site: Node): Promise<void> {
    const { target } = handler
    if (handler.once) this.remove(handler)
    target.events.push({ op: "Invoke", handler })
    const callback = this.host.callable(handler.callback) ? handler.callback : await this.host.vm.read(handler.callback, "handleEvent", site)
    try {
      await this.host.vm.invoke(callback, [event], handler.node, this.host.callable(handler.callback) ? target : handler.callback)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
    }
  }

  attempt(signal: SignalValue, target: string, site: Node): void {
    const frame = this.host.schedule.context.effect ?? "entry"
    const scope = this.workflows.get(frame) ?? new Map()
    this.workflows.set(frame, scope)
    const flow = scope.get(signal) ?? { signal, requests: new Map<string, number>(), work: [] }
    scope.set(signal, flow)
    const previous = flow.requests.get(target) ?? 0
    flow.work.push({ site, op: "Attempt", target, previous, step: ++this.order, time: this.host.schedule.now })
    flow.requests.set(target, previous + 1)
  }

  commit(site: Node, signal: SignalValue | undefined): void {
    const scope = this.workflows.get(this.host.schedule.context.effect ?? "entry")
    if (scope === undefined || !this.host.config.commitAfterAbort) return
    const flow = signal === undefined ? (scope.size === 1 ? scope.values().next().value : undefined) : scope.get(signal)
    if (flow === undefined) {
      this.host.issue(ABORT, site, "This observable write has more than one candidate request signal and no resolved value lineage.")
      return
    }
    flow.work.push({ site, op: "Commit", target: this.host.site(site).file, previous: 0, step: ++this.order, time: this.host.schedule.now })
  }

  finishListeners(outside: ReadonlySet<Value>): void {
    for (const signal of this.signals) {
      const reachable = signal.outlives || outside.has(signal)
      const active = signal.stamp === undefined
      const sources = signal.origins.map((root) => root.id)
      const retainedSources = signal.origins.filter((root) => root.outlives || outside.has(root)).map((root) => root.id)
      const outlives = reachable || (active && retainedSources.length > 0)
      const life = term("SignalLifetime", reachable, active, seq(sources), seq(retainedSources))
      const events = signal.events.slice()
      for (const event of events) {
        if (event.op !== "Listen") continue
        const handler = event.handler
        this.host.emit({
          rule: ABORT,
          node: handler.node,
          property: "An abort listener does not remain registered on a retained signal after the operation.",
          proposition: term("ListenerReleased", key(handler), life, seq(events.map(listenerEvent))),
          violation: "This operation finishes while its abort listener remains registered on a signal that outlives the operation.",
          evidence: {
            signal: signal.id,
            listener: handler.id,
            capture: handler.capture,
            once: handler.once,
            outlives,
            reachable,
            active,
            sources,
            retainedSources,
            events: events.map(listenerEvent),
          },
          replay: async () => replayListener(handler, events, outlives),
        })
      }
    }
  }

  finishWorkflows(): void {
    for (const scope of this.workflows.values()) for (const { signal, work } of scope.values()) this.reportWorkflow(signal, work)
  }

  private reportWorkflow(signal: SignalValue, work: readonly WorkStamp[]): void {
    const marks = this.marks.filter((mark) => mark.signal === signal.id)
    const before = marks.map(({ step, time }) => term("Aborted", signal.id, step, time))
    const bySite = new Map<Node, WorkStamp[]>()
    for (const entry of work) {
      const reached = bySite.get(entry.site) ?? []
      reached.push(entry)
      bySite.set(entry.site, reached)
    }
    for (const [node, lane] of bySite) {
      const points = lane.map(({ op, step, time, previous }) => (op === "Commit" ? term(op, signal.id, step, time) : term(op, signal.id, step, time, previous)))
      this.host.emit({
        rule: ABORT,
        node,
        property: "This source site performs neither a repeat Fetch attempt nor an observable commit after its associated signal aborts.",
        proposition: term("AbortHistorySafe", seq(before), seq(points)),
        violation: "This site retries or commits observable state after the associated signal has already aborted.",
        evidence: {
          signal: signal.id,
          sources: signal.origins.map((item) => item.id),
          aborts: marks,
          work: lane.map(({ site, ...rest }) => ({ ...rest, site: this.host.site(site) })),
          workflow: work.map(({ site, ...rest }) => ({ ...rest, site: this.host.site(site) })),
          clock: [...this.host.schedule.timing],
        },
        replay: async () => replayWork(marks, lane),
      })
    }
  }
}

const replayListener = (handler: Handler, events: readonly ListenerEvent[], outlives: boolean): Readonly<Record<string, unknown>> | undefined => {
  if (!outlives) return undefined
  const controller = new globalThis.AbortController()
  const target = handler.target.dependent ? globalThis.AbortSignal.any([controller.signal]) : controller.signal
  let invocations = 0
  const listener = (): void => {
    invocations += 1
  }
  for (const { op, handler: entry } of events) {
    if (entry.id !== handler.id || entry.capture !== handler.capture) continue
    if (op === "Listen") target.addEventListener("abort", listener, { capture: entry.capture, once: entry.once })
    else if (op === "Remove") target.removeEventListener("abort", listener, entry.capture)
  }
  // This is a listener-registration probe, not a second AbortController.abort().
  target.dispatchEvent(new globalThis.Event("abort"))
  return invocations === 1 ? { signal: handler.target.id, listener: handler.id, retained: true, invocations } : undefined
}

const replayWork = async (marks: readonly SignalStamp[], items: readonly WorkStamp[]): Promise<Readonly<Record<string, unknown>> | undefined> => {
  const actions = [...marks, ...items].toSorted((left, right) => left.step - right.step)
  const controller = new globalThis.AbortController()
  for (const action of actions) {
    if (!("op" in action)) controller.abort()
    else if (controller.signal.aborted && (action.op === "Commit" || action.previous > 0)) {
      try {
        if (action.op === "Attempt") {
          // Use a synthetic loopback HTTP request. The aborted signal is
          // checked before the runtime could open a connection.
          await globalThis.fetch("http://127.0.0.1:0/screenproof-preaborted", { signal: controller.signal })
        } else controller.signal.throwIfAborted()
      } catch (error) {
        if (error instanceof Error && error.name === "AbortError")
          return { operation: action.op, step: action.step, time: action.time, previousAttempts: action.previous, target: action.target, aborted: true, nativeError: error.name }
      }
    }
  }
  return undefined
}
