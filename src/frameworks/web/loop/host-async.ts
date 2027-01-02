import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import { Opaque } from "../storage/model"
import { ListValue, RecordValue, ScriptThrow, isScalar, scalar, string, undef, type Realm, type Run, type Value } from "../storage/values"
import type { Frame } from "../storage/vm"
import { ClockNumber } from "./clocks"
import { LoopEvent, LoopTarget, field } from "./dom-values"
import type { LoopHost } from "./host"
import { LoopOpaque, REJECT, type Site } from "./model"
import { requestedDelay } from "./time"

export class LoopPort extends LoopTarget {
  other?: LoopPort
  started = false
  closed = false
  constructor(id: number) {
    super("MessagePort", id)
  }
}

export class LoopResponse extends RecordValue {
  bodyUsed = false

  constructor(
    readonly url: string,
    readonly status: number,
    readonly payload: string | undefined
  ) {
    super("Response")
    this.setProperty("url", scalar(url))
    this.setProperty("status", scalar(status))
    this.setProperty("ok", scalar(status >= 200 && status < 300))
  }
}

const clone = (value: Value, node: Node, memo = new Map<RecordValue, RecordValue>()): Value => {
  if (isScalar(value)) return value
  if (!(value instanceof RecordValue) || (value.type !== "object" && !(value instanceof ListValue)))
    throw new Opaque(node, "Message serialization requires a supported plain payload without transfers.")
  const prior = memo.get(value)
  if (prior !== undefined) return prior
  const next = value instanceof ListValue ? new ListValue([]) : new RecordValue()
  memo.set(value, next)
  if (next instanceof ListValue && value instanceof ListValue) next.elements.push(...value.elements.map((item) => clone(item, node, memo)))
  for (const [key, item] of value.properties) next.setProperty(key, clone(item, node, memo))
  return next
}

const jsonValue = (value: unknown): Value => {
  if (value === null || typeof value === "string" || typeof value === "boolean" || typeof value === "number") return scalar(value)
  if (Array.isArray(value)) return new ListValue(value.map(jsonValue))
  if (typeof value === "object" && value !== null) {
    const object = new RecordValue()
    for (const [key, entry] of Object.entries(value)) object.setProperty(key, jsonValue(entry))
    return object
  }
  return undef
}

interface Raf {
  readonly id: number
  readonly callback: Value
  readonly node: Node
  readonly cause: number
}

export class LoopAsync {
  readonly ports: LoopPort[] = []
  private frames: Raf[] = []
  private nextFrame = 1
  private queuedRender = false
  private rendering = false
  private renderAgainSite?: Site
  private readonly renderContributors = new Set<number>()
  private readonly cancelFrameIds = new Set<number>()

  constructor(readonly host: LoopHost) {}

  get vm(): LoopHost["vm"] {
    return this.host.vm
  }

  async *callback(callback: Value, args: readonly Value[], thisValue: Value, node: Node, realm: Realm): Run<void> {
    if (!this.vm.callable(callback)) throw new ScriptThrow(undefined, "TypeError", "A scheduled callback must be callable.")
    yield* this.vm.invoke(callback, args, thisValue, node, this.host.events.frameFor(realm))
  }

  timer(callback: Value, time: Value, args: readonly Value[], frame: Frame, node: Node, repeat: boolean): Value {
    if (!this.vm.callable(callback)) throw new Opaque(node, "Timer script strings or unresolved callbacks need dynamic code semantics.")
    if (!isScalar(time) || typeof time.raw === "bigint") throw new Opaque(node, "The timer delay requires supported Web IDL long conversion.")
    const milliseconds = requestedDelay(Number(time.raw))
    return scalar(this.vm.loop.setTimer(frame.realm, milliseconds, this.vm.site(node), () => this.callback(callback, args, this.host.window, node, frame.realm), repeat))
  }

  clear(input: Value, node: Node): void {
    if (!isScalar(input) || typeof input.raw === "bigint") throw new Opaque(node, "The cancelled timer identity requires a supported conversion.")
    this.vm.loop.clearTimer(Number(input.raw) | 0)
  }

  micro(callback: Value, frame: Frame, node: Node): void {
    if (!this.vm.callable(callback)) throw new ScriptThrow(undefined, "TypeError", "queueMicrotask requires a callable.")
    this.vm.loop.enqueue(frame.realm, "Microtask", "Run queueMicrotask callback", () => this.callback(callback, [], undef, node, frame.realm), {
      site: this.vm.site(node),
      signature: () => [callback],
    })
  }

  requestRender(site: Site, registrar = this.vm.loop.cause): void {
    if (registrar >= 0) this.renderContributors.add(registrar)
    if (this.queuedRender) return
    if (this.rendering) {
      this.renderAgainSite = site
      return
    }
    this.queuedRender = true
    this.vm.loop.enqueue(this.host.realm, "Render", "Update rendering", () => this.render(), { site, parents: [registrar, -1] })
  }

  raf(callback: Value, node: Node): Value {
    if (!this.vm.callable(callback)) throw new ScriptThrow(undefined, "TypeError", "requestAnimationFrame requires a callable.")
    const id = this.nextFrame++
    const site = this.vm.site(node)
    this.frames.push({ id, callback, node, cause: this.vm.loop.cause })
    this.requestRender(site)
    return scalar(id)
  }

  cancelFrame(value: Value, node: Node): void {
    if (!isScalar(value) || typeof value.raw === "bigint") throw new Opaque(node, "The animation frame handle requires a supported conversion.")
    this.cancelFrameIds.add(Number(value.raw) >>> 0)
  }

  private async *render(): Run<void> {
    this.queuedRender = false
    const { loop } = this.vm
    let parent = -1
    for (const source of this.renderContributors) parent = parent < 0 ? source : loop.addCause("Coalesced rendering requests", [parent, source])
    this.renderContributors.clear()
    const site = loop.active!.site!
    yield* loop.withCause("Rendering opportunity", site, parent, () => this.deliverFrame())
  }

  private async *deliverFrame(): Run<void> {
    this.rendering = true
    const ready = this.frames
    this.frames = []
    const realm = this.host.realm
    const host = this.host
    try {
      for (const frame of ready) {
        if (this.cancelFrameIds.delete(frame.id)) continue
        const site = this.vm.site(frame.node)
        yield* this.vm.loop.withCause("Run animation frame callback", site, frame.cause, async function* () {
          try {
            yield* host.asynchronous.callback(frame.callback, [new ClockNumber(host.vm.loop.time.current, 0, 0)], undef, frame.node, realm)
          } catch (error) {
            if (!(error instanceof ScriptThrow)) throw error
            host.vm.loop.mark("animation callback threw", site, { name: error.name })
          }
          await host.vm.loop.callbackCheckpoint(realm)
        })
        if (this.vm.loop.stopped) return
      }
      yield* this.host.observers.deliverResize()
    } finally {
      this.rendering = false
    }
    if (this.renderAgainSite !== undefined) {
      const site = this.renderAgainSite
      this.renderAgainSite = undefined
      this.requestRender(site)
    }
  }

  messageChannel(): Value {
    const channel = new RecordValue("MessageChannel")
    const one = new LoopPort(this.host.allocate())
    const two = new LoopPort(this.host.allocate())
    one.other = two
    two.other = one
    this.ports.push(one, two)
    channel.setProperty("port1", one)
    channel.setProperty("port2", two)
    return channel
  }

  post(port: LoopPort, value: Value, extra: Value, node: Node, realm: Realm): void {
    const transfer = extra instanceof ListValue ? extra : field(extra, "transfer")
    if (transfer !== undefined && (!(transfer instanceof ListValue) || transfer.elements.length > 0))
      throw new Opaque(node, "MessagePort transfers are outside the single-agent event loop projection.")
    const target = port.other
    if (port.closed || target === undefined || target.closed) return
    const data = clone(value, node)
    const events = this.host.events
    this.vm.loop.enqueue(
      realm,
      "Port",
      "Deliver MessagePort message",
      async function* () {
        if (!target.closed) yield* events.dispatch(target, new LoopEvent("message", false, false, true, data), realm, true)
      },
      { site: this.vm.site(node), queue: "port:" + target.id, enabled: () => target.started || target.closed }
    )
  }

  postWindow(value: Value, targetOrigin: Value, extra: Value, node: Node, realm: Realm): void {
    const options = targetOrigin instanceof RecordValue
    const origin = string(options ? (field(targetOrigin, "targetOrigin") ?? scalar("/")) : targetOrigin, node)
    const transfer = options ? field(targetOrigin, "transfer") : extra
    if (transfer !== undefined && !(isScalar(transfer) && transfer.raw === undefined) && (!(transfer instanceof ListValue) || transfer.elements.length > 0))
      throw new Opaque(node, "Window transfers are outside the local event loop projection.")
    if (origin !== "*" && origin !== "/" && origin !== this.host.origin) return
    const data = clone(value, node)
    const { events, window } = this.host
    this.vm.loop.enqueue(
      realm,
      "Port",
      "Deliver window message",
      async function* () {
        const event = new LoopEvent("message", false, false, true, data)
        event.setProperty("origin", scalar(origin === "*" || origin === "/" ? "https://screenproof.invalid" : origin))
        event.setProperty("source", window)
        yield* events.dispatch(window, event, realm, true)
      },
      { site: this.vm.site(node), queue: "posted message task source" }
    )
  }

  fetch(input: Value, init: Value, node: Node, frame: Frame): Value {
    const future = this.host.promises.make(this.vm.site(node))
    const urlValue = input instanceof RecordValue ? (field(input, "url") ?? field(input, "href") ?? input) : input
    const urlText = string(urlValue, node)
    const method = string(field(init, "method") ?? field(input, "method") ?? scalar("GET"), node).toUpperCase()
    const mode = string(field(init, "mode") ?? scalar("cors"), node)
    if (!["cors", "same-origin", "no-cors"].includes(mode)) throw new Opaque(node, "This fetch mode requires a separate destination and request-policy projection.")
    if (field(init, "signal") !== undefined || field(input, "signal") !== undefined)
      throw new LoopOpaque(node, "AbortSignal-dependent fetch completion needs abort ordering.", REJECT)
    let url: URL
    try {
      url = new URL(urlText, this.host.url)
    } catch {
      this.vm.loop.settle(future, { ok: false, error: new ScriptThrow(undefined, "TypeError", "Invalid fetch URL.") })
      return future
    }
    if (url.protocol !== "http:" && url.protocol !== "https:" && url.protocol !== "data:") throw new Opaque(node, "The fetch URL scheme has unavailable load semantics.")
    const token = method !== "" && [...method].every((ch) => "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!#$%&'*+-.^_`|~".includes(ch))
    const foreign = url.protocol !== "data:" && url.origin !== this.host.origin
    if (
      !token ||
      url.username !== "" ||
      url.password !== "" ||
      ["CONNECT", "TRACE", "TRACK"].includes(method) ||
      (mode === "same-origin" && foreign) ||
      (mode === "no-cors" && !["GET", "HEAD", "POST"].includes(method)) ||
      ((method === "GET" || method === "HEAD") && field(init, "body") !== undefined && field(init, "body") !== undef)
    ) {
      this.vm.loop.settle(future, { ok: false, error: new ScriptThrow(undefined, "TypeError", "Invalid fetch request.") })
      return future
    }
    if (url.protocol !== "data:") this.host.effect("network request", url.href, node, { method })
    let ownBody: string | undefined
    if (url.protocol === "data:") {
      const comma = url.pathname.indexOf(",")
      if (comma < 0 || url.pathname.slice(0, comma).endsWith(";base64")) throw new Opaque(node, "Data URL response decoding is outside the local fetch fragment.")
      try {
        ownBody = decodeURIComponent(url.pathname.slice(comma + 1))
      } catch {
        throw new Opaque(node, "The data URL has invalid percent-encoded response text.")
      }
    } else if (url.origin === this.host.origin) ownBody = this.host.readText(url.pathname.slice(1))
    const site = this.vm.site(node)
    this.vm.loop.enqueue(
      frame.realm,
      "Network",
      "Settle fetch response",
      () => {
        const key = this.vm.loop.active!.key
        const result = url.protocol === "data:" ? 200 : this.vm.loop.choose([200, 404, 0], "input", key + ":response")
        if (result === 0) this.vm.loop.settle(future, { ok: false, error: new ScriptThrow(undefined, "TypeError", "Network error.") })
        else this.vm.loop.settle(future, { ok: true, value: new LoopResponse(url.href, mode === "no-cors" && foreign ? 0 : result, result === 200 ? ownBody : undefined) })
      },
      { site, parallel: true }
    )
    return future
  }

  response(response: LoopResponse, format: string, node: Node, frame: Frame): Value {
    const site = this.vm.site(node)
    const future = this.host.promises.make(site)
    if (response.bodyUsed) {
      this.vm.loop.settle(future, { ok: false, error: new ScriptThrow(undefined, "TypeError", "Response body has already been consumed.") })
      return future
    }
    const text = response.payload
    if (text === undefined) throw new Opaque(node, "The fetched response body is unavailable in the closed fixture.")
    response.bodyUsed = true
    this.vm.loop.enqueue(
      frame.realm,
      "Network",
      "Read local response body",
      () => {
        try {
          const value = format === "json" ? jsonValue(JSON.parse(text)) : scalar(text)
          this.vm.loop.settle(future, { ok: true, value })
        } catch {
          this.vm.loop.settle(future, { ok: false, error: new ScriptThrow(undefined, "SyntaxError", "Invalid JSON response.") })
        }
      },
      { site, parallel: true }
    )
    return future
  }

  frameState(): readonly unknown[] {
    return [this.nextFrame, this.queuedRender, this.rendering, this.frames.map(({ id, callback }) => [id, callback]), [...this.cancelFrameIds]]
  }

  fingerprint(value: object): readonly unknown[] | null | undefined {
    if (value instanceof LoopPort) return [value.id, value.other, value.started, value.closed, this.host.events.fingerprint(value)]
    if (value instanceof LoopResponse) return [value.url, value.status, value.payload, value.bodyUsed]
    if (value instanceof ClockNumber) return null
    return undefined
  }
}
