import { URL } from "node:url"
import type { Identifier, Node } from "../../../lang/ts"
import { computeDigest } from "../../../receipt"
import { Opaque } from "../storage/model"
import { Builtin, Future, RecordValue, ScriptThrow, isScalar, runAction, scalar, string, undef, type Realm, type Run, type Value } from "../storage/values"
import { unhandled, type Frame, type HostHooks, type Unhandled } from "../storage/vm"
import { ClockNumber } from "./clocks"
import { LoopEvent, LoopTarget } from "./dom-values"
import { LoopEvents } from "./events"
import { stateFingerprint } from "./fingerprint"
import { LoopAsync, LoopResponse } from "./host-async"
import { LoopDomApi } from "./host-dom"
import { DRIFT, LoopOpaque, locationOf, RACE, type LoopRule, type Site } from "./model"
import { LoopObservers } from "./observers"
import { LoopPromises, resolverFingerprint } from "./promises"
import type { LoopSchedule } from "./schedule"
import type { LoopProject, LoopScene } from "./source"
import { LoopStyles } from "./styles"
import { LoopTree } from "./tree"
import { LoopVm } from "./vm"

export interface EffectObservation {
  readonly kind: string
  readonly target: string
  readonly site: Site
  readonly cause: number
  readonly step: number
}

const globals = [
  "Promise",
  "MutationObserver",
  "ResizeObserver",
  "MessageChannel",
  "EventTarget",
  "Event",
  "CustomEvent",
  "MouseEvent",
  "PointerEvent",
  "FocusEvent",
  "MessageEvent",
  "setTimeout",
  "setInterval",
  "clearTimeout",
  "clearInterval",
  "queueMicrotask",
  "requestAnimationFrame",
  "cancelAnimationFrame",
  "fetch",
  "open",
  "postMessage",
  "Date",
]
const storageMethods = new Set(["getItem", "setItem", "removeItem", "clear", "key"])
const locationMethods = new Set(["assign", "replace", "reload"])

class LocalStorage extends RecordValue {
  readonly items = new Map<string, string>()

  constructor(readonly area: string) {
    super("Storage")
  }
}

export class LoopHost implements HostHooks {
  readonly origin = "https://screenproof.invalid"
  readonly url: string
  readonly window: LoopTarget
  readonly document: LoopTarget
  readonly realm: Realm
  readonly vm: LoopVm
  readonly events: LoopEvents
  readonly tree: LoopTree
  readonly observers: LoopObservers
  readonly dom: LoopDomApi
  readonly asynchronous: LoopAsync
  readonly promises: LoopPromises
  readonly effects: EffectObservation[] = []
  readonly location = new RecordValue("Location")
  readonly performance = new RecordValue("Performance")
  readonly navigator = new RecordValue("Navigator")
  readonly localStorage = new LocalStorage("localStorage")
  readonly sessionStorage = new LocalStorage("sessionStorage")
  ready = "loading"
  private nextId = 1
  private readonly canonical = new Map<string, Builtin>()

  constructor(
    readonly project: LoopProject,
    readonly scene: LoopScene,
    readonly loop: LoopSchedule,
    active: ReadonlySet<LoopRule>,
    readonly readSource: (path: string) => string | undefined
  ) {
    this.url = new URL(scene.plan.path, this.origin + "/").href
    this.window = new LoopTarget("window", this.allocate())
    this.document = new LoopTarget("document", this.allocate())
    this.realm = { id: 1, agent: 1, cluster: 1, type: "window", session: 1, path: scene.plan.path, modules: new Map(), global: this.window, initialized: true }
    this.vm = new LoopVm(project, loop, this, active.has(RACE))
    this.vm.identify(this.window, "window")
    this.events = new LoopEvents(this.vm, this.window, this.document)
    this.asynchronous = new LoopAsync(this)
    this.observers = new LoopObservers(this.vm, (scene.document?.sheets.length ?? 0) > 0, (site, registrar) => this.asynchronous.requestRender(site, registrar))
    this.tree = new LoopTree(this.vm, this.events, this.observers, () => this.allocate(), scene.document)
    if (scene.document !== undefined && (scene.document.sheets.length > 0 || scene.document.issues.some((issue) => issue.startsWith("stylesheet"))))
      this.tree.styles = new LoopStyles(scene.document, project.stylesheets)
    this.dom = new LoopDomApi(this)
    this.promises = new LoopPromises(this.vm)
    this.performance.setProperty("now", this.method("performance.now"))
    this.performance.setProperty("timeOrigin", scalar(1_700_000_000_000))
    this.navigator.setProperty("sendBeacon", this.method("navigator.sendBeacon"))
    const numberSlots = new Set(this.scene.quotient.keys())
    this.loop.capture = (jobs) => {
      if (jobs.some((job) => job.signature === undefined)) return undefined
      const scopes = [...this.realm.modules.values()].map(({ scope }) => scope)
      const roots = [
        this.window,
        this.document,
        this.tree.html,
        this.tree.focusTarget,
        this.localStorage,
        this.sessionStorage,
        ...scopes,
        this.observers.mutations,
        this.observers.resizes,
        this.asynchronous.ports,
        this.loop.waiting.map(({ key }) => key),
        this.loop.handleState(),
        this.asynchronous.frameState(),
        jobs.map((job) => [job.label, job.site === undefined ? undefined : locationOf(job.site), job.signature!()]),
      ]
      return stateFingerprint(
        roots,
        (node) => locationOf(this.vm.site(node)),
        (value) => {
          if (value instanceof LocalStorage) return [value.area, [...value.items]]
          if (value instanceof Future) return this.loop.promiseState(value)
          if (value instanceof LoopEvent)
            return [
              value.event,
              value.target,
              value.current,
              value.phase,
              value.bubbles,
              value.cancelable,
              value.trusted,
              value.prevented,
              value.stopped,
              value.immediatelyStopped,
              value.passive,
              value.dispatching,
              value.data,
              [...value.properties],
            ]
          const asyncState = this.asynchronous.fingerprint(value)
          if (asyncState !== undefined) return asyncState
          return resolverFingerprint(value) ?? this.observers.fingerprint(value) ?? this.tree.fingerprint(value)
        },
        numberSlots
      )
    }
    const { events, window, realm } = this
    const notify = (type: string) =>
      async function* (promise: Future): Run<void> {
        const event = new LoopEvent(type, false, type === "unhandledrejection", true)
        event.setProperty("promise", promise)
        if (promise.completion?.ok === false) event.setProperty("reason", promise.completion.error.value)
        yield* events.dispatch(window, event, realm, true)
      }
    this.loop.onReject = notify("unhandledrejection")
    this.loop.onHandled = notify("rejectionhandled")
  }

  allocate(): number {
    return this.nextId++
  }

  method(name: string): Builtin {
    const prior = this.canonical.get(name)
    if (prior !== undefined) return prior
    const method = new Builtin(name)
    this.canonical.set(name, method)
    return method
  }

  exposed(name: string): Value | undefined {
    if (this.window.properties.has(name)) return this.window.properties.get(name)
    if (name === "window" || name === "self" || name === "globalThis") return this.window
    if (name === "document") return this.document
    if (name === "location") return this.location
    if (name === "localStorage") return this.localStorage
    if (name === "sessionStorage") return this.sessionStorage
    if (name === "performance") return this.performance
    if (name === "navigator") return this.navigator
    if (["addEventListener", "removeEventListener", "dispatchEvent"].includes(name)) return this.method("dom." + name)
    if (globals.includes(name)) return this.method(name)
    if (name.startsWith("on")) return this.window.listeners.find((listener) => !listener.removed && listener.property && listener.event === name.slice(2))?.callback
    return undefined
  }

  global(name: string): Value | Unhandled {
    return this.exposed(name) ?? unhandled
  }

  assignGlobal(node: Identifier, value: Value): boolean {
    if (node.text.startsWith("on")) return this.dom.set(this.window, node.text, value, node)
    if (node.text !== "location") return false
    this.navigate(string(value, node), node)
    return true
  }

  async *get(receiver: Value, key: string, node: Node): Run<Value | Unhandled> {
    return yield* runAction(this.read(receiver, key, node))
  }

  private read(receiver: Value, key: string, node: Node): Value | Unhandled {
    if (receiver === this.window) {
      const value = this.exposed(key)
      if (value !== undefined) return value
    }
    if (receiver === this.location) {
      if (locationMethods.has(key)) return this.method("location." + key)
      const url = new URL(this.url)
      if (key === "href") return scalar(url.href)
      if (key === "origin") return scalar(url.origin)
      if (key === "hash") return scalar(url.hash)
      if (key === "pathname") return scalar(url.pathname)
    }
    if (receiver instanceof LocalStorage) {
      if (key === "length") return scalar(receiver.items.size)
      if (storageMethods.has(key)) return this.method("Storage." + key)
      return scalar(receiver.items.get(key))
    }
    if (receiver instanceof LoopResponse) {
      if (key === "bodyUsed") return scalar(receiver.bodyUsed)
      if (key === "json" || key === "text") return this.method("Response." + key)
    }
    if (receiver instanceof Future && ["then", "catch", "finally"].includes(key)) return this.method("promise." + key)
    if (receiver instanceof Builtin && (receiver.name === "Promise" || receiver.name === "Date") && !["bind", "call", "apply"].includes(key))
      return this.method(receiver.name + "." + key)
    return this.dom.get(receiver, key, node) ?? unhandled
  }

  async *set(receiver: Value, key: string, value: Value, node: Node): Run<boolean> {
    return yield* runAction(this.write(receiver, key, value, node))
  }

  private write(receiver: Value, key: string, value: Value, node: Node): boolean {
    if (receiver === this.location && (key === "href" || key === "pathname" || key === "hash")) {
      const text = string(value, node)
      const url = new URL(this.url)
      if (key === "href") this.navigate(text, node)
      else {
        if (key === "pathname") url.pathname = text
        else url.hash = text
        this.navigate(url.href, node)
      }
      return true
    }
    if (receiver === this.window && key === "location") {
      this.navigate(string(value, node), node)
      return true
    }
    if (receiver instanceof LocalStorage) {
      this.store(receiver, key, string(value, node), node)
      return true
    }
    if (receiver === this.document && key === "cookie") throw new Opaque(node, "Cookie writes need cookie-origin and document policy semantics.")
    if (receiver instanceof Builtin || receiver instanceof Future) throw new Opaque(node, "Replacing a native class or promise method needs prototype mutation semantics.")
    return this.dom.set(receiver, key, value, node)
  }

  effect(kind: string, target: string, node: Node, detail?: Readonly<Record<string, unknown>>): void {
    const site = this.vm.site(node)
    const step = this.loop.mark(kind, site, { target, ...detail })
    this.effects.push({ kind, target, site, step, cause: this.loop.cause })
  }

  navigate(destination: string, node: Node): void {
    let url: URL
    try {
      url = new URL(destination, this.url)
    } catch {
      throw new ScriptThrow(undefined, "SyntaxError", "Invalid navigation URL.")
    }
    if (url.protocol !== "http:" && url.protocol !== "https:") throw new Opaque(node, "Navigation scheme is outside the local page transition model.")
    const previous = new URL(this.url)
    if (url.hash !== "" && url.origin === previous.origin && url.pathname === previous.pathname && url.search === previous.search) return
    this.effect("navigation request", url.href, node)
  }

  readText(path: string): string | undefined {
    const text = this.readSource(path)
    this.loop.mark("read local response fixture", undefined, { path, digest: text === undefined ? undefined : computeDigest(text) })
    return text
  }

  private store(storage: LocalStorage, key: string, value: string | undefined, node: Node): void {
    const old = storage.items.get(key)
    if (old === value) return
    if (value === undefined) storage.items.delete(key)
    else storage.items.set(key, value)
    this.effect("storage write", storage.area + ":" + key, node)
  }

  private storageCall(target: LocalStorage, name: string, args: readonly Value[], node: Node): Value {
    const first = args[0] ?? undef
    if (name === "getItem") return scalar(target.items.get(string(first, node)) ?? null)
    if (name === "key") {
      if (!isScalar(first) || typeof first.raw === "bigint") throw new Opaque(node, "Storage key index requires an ordinary number.")
      return scalar([...target.items.keys()][Number(first.raw) >>> 0] ?? null)
    }
    if (name === "clear") for (const key of target.items.keys()) this.store(target, key, undefined, node)
    if (name === "removeItem") this.store(target, string(first, node), undefined, node)
    if (name === "setItem") this.store(target, string(first, node), string(args[1] ?? undef, node), node)
    return undef
  }

  async *call(target: Builtin, args: readonly Value[], receiver: Value, node: Node, frame: Frame, constructing: boolean): Run<Value | Unhandled> {
    const name = target.name
    const first = args[0] ?? undef
    const second = args[1] ?? undef
    if (this.promises.handles(target)) return yield* this.promises.call(target, args, receiver, node, frame, constructing)
    if (constructing) {
      if (name === "MessageChannel") return this.asynchronous.messageChannel()
      return this.dom.create(name, args, node, frame) ?? unhandled
    }
    if (name.startsWith("dom.")) return yield* this.dom.call(target, args, receiver, node, frame)
    if (globals.includes(name) && name !== "Date" && receiver !== this.window && !(isScalar(receiver) && receiver.raw === undefined))
      throw new ScriptThrow(undefined, "TypeError", "The Window method needs a Window receiver.")
    if (name === "setTimeout" || name === "setInterval") return this.asynchronous.timer(first, second, args.slice(2), frame, node, name === "setInterval")
    if (name === "clearTimeout" || name === "clearInterval") {
      this.asynchronous.clear(first, node)
      return undef
    }
    if (name === "requestAnimationFrame") return this.asynchronous.raf(first, node)
    if (name === "cancelAnimationFrame") {
      this.asynchronous.cancelFrame(first, node)
      return undef
    }
    if (name === "queueMicrotask") {
      this.asynchronous.micro(first, frame, node)
      return undef
    }
    if (name === "Date.now") {
      if (this.loop.time.ticksPerMillisecond !== 1) throw new LoopOpaque(node, "Dynamic Date.now resolution needs the integer wall-clock profile.", DRIFT)
      return new ClockNumber(this.loop.time.current, 0, 1_700_000_000_000)
    }
    if (name === "performance.now" && receiver === this.performance) return new ClockNumber(this.loop.time.current, 0, 0)
    if (name === "fetch") return this.asynchronous.fetch(first, second, node, frame)
    if (name === "postMessage") {
      this.asynchronous.postWindow(first, args[1] ?? scalar("/"), args[2] ?? undef, node, frame.realm)
      return undef
    }
    if (name.startsWith("Storage.") && receiver instanceof LocalStorage) return this.storageCall(receiver, name.slice("Storage.".length), args, node)
    if (name.startsWith("Response.") && receiver instanceof LoopResponse) return this.asynchronous.response(receiver, name.slice("Response.".length), node, frame)
    if (name.startsWith("location.") && receiver === this.location) {
      this.navigate(name === "location.reload" ? this.url : string(first, node), node)
      return undef
    }
    if (name === "open") {
      const targetName = args[1] === undefined ? "_blank" : string(second, node)
      if (targetName !== "_self") throw new Opaque(node, "Popup navigation requires a transient activation and window policy model.")
      this.navigate(string(first, node), node)
      return this.window
    }
    if (name === "navigator.sendBeacon" && receiver === this.navigator) {
      const url = new URL(string(first, node), this.url)
      if (url.protocol !== "http:" && url.protocol !== "https:") return scalar(false)
      this.effect("network request", url.href, node, { method: "POST", initiator: "beacon" })
      return scalar(true)
    }
    return unhandled
  }
}
