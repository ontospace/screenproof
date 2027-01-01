import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import { Signals } from "./abort"
import { AtomicWaits } from "./atomics"
import { dispatch, EventTargetValue, eventCall, eventGet } from "./events"
import { IndexedDb } from "./idb"
import { WebLocks } from "./locks"
import { Memory, raceProjections } from "./memory"
import { constructors } from "./memory-values"
import { Messages } from "./messages"
import { Opaque, type Projection } from "./model"
import type { Scheduler } from "./scheduler"
import { origin, type DocumentPlan, type Project } from "./source"
import { WebStorage, storageScope } from "./web-storage"
import { Builtin, Future, RecordValue, ScriptThrow, Unknown, prop, raw, scalar, string, undef, type Realm, type Run, type Value } from "./values"
import { Vm, unhandled, type Frame, type HostHooks, type Unhandled } from "./vm"

interface Timer {
  readonly id: number
  readonly realm: Realm
  readonly delay: number
  done: boolean
}

export class Host implements HostHooks {
  readonly vm: Vm
  readonly memory: Memory
  readonly atomics: AtomicWaits
  readonly locks: WebLocks
  readonly idb: IndexedDb
  readonly storage: WebStorage
  readonly messages: Messages
  readonly signals: Signals
  private readonly timers: Timer[] = []
  private readonly navigator = new RecordValue("Navigator")
  private readonly network = new RecordValue("Network")
  private readonly documents = new Map<Realm, EventTargetValue>()
  private readonly availableLoad = new Set<Realm>()

  constructor(
    readonly project: Project,
    readonly schedule: Scheduler,
    isolated: boolean
  ) {
    this.vm = new Vm(project, schedule, this)
    this.memory = new Memory(schedule, isolated)
    this.signals = new Signals(schedule)
    this.atomics = new AtomicWaits(this.memory)
    this.locks = new WebLocks(schedule)
    this.navigator.properties.set("locks", this.locks.api)
    this.idb = new IndexedDb(schedule, this.memory.transfer)
    this.idb.attach(this.vm)
    this.storage = new WebStorage(schedule, (realm, area, key, prior, value) => this.storageEvent(realm, area, key, prior, value))
    this.messages = new Messages(
      project,
      this.memory,
      (realm, document, node) => this.startDocument(realm, document, node),
      (source, destination) => this.storage.copySession(source, destination)
    )
  }

  startDocument(realm: Realm, plan: DocumentPlan, site: Node, after?: () => Run<void>): void {
    this.schedule.task(realm, "Evaluate document scripts", "document-start", () => this.document(realm, plan, site, after))
  }

  private async *document(realm: Realm, plan: DocumentPlan, site: Node, after?: () => Run<void>): Run<void> {
    if (plan.incomplete !== undefined) throw new Opaque(site, plan.incomplete)
    const document = this.documentObject(realm)
    const deferred = plan.scripts.filter((script) => script.deferred)
    for (const script of plan.scripts) if (!script.deferred) yield* this.vm.module(script.path, realm, script.module)
    for (const child of plan.frames ?? []) this.messages.startFrame(realm, child, site, this.vm)
    document.properties.set("readyState", scalar("interactive"))
    if (deferred.length > 0 && ((plan.frames?.length ?? 0) > 0 || plan.scripts.some((script) => !script.deferred)))
      this.schedule.task(realm, "Evaluate deferred scripts", "document-deferred", () => this.finishDocument(realm, deferred, site, after))
    else yield* this.finishDocument(realm, deferred, site, after)
  }

  private async *finishDocument(realm: Realm, scripts: DocumentPlan["scripts"], site: Node, after?: () => Run<void>): Run<void> {
    for (const script of scripts) yield* this.vm.module(script.path, realm, script.module)
    realm.initialized = true
    if (after !== undefined) yield* after()
    const target = realm.global as EventTargetValue
    const document = this.documentObject(realm)
    if (document.has("DOMContentLoaded") || target.has("DOMContentLoaded"))
      this.schedule.task(realm, "Dispatch DOMContentLoaded", "document-lifecycle", () => this.readyEvents(realm, site, "DOMContentLoaded"))
    if (target.has("load") || document.has("load")) {
      this.availableLoad.add(realm)
      this.schedule.task(realm, "Finish document load", "document-lifecycle", () => this.readyEvents(realm, site, "load"))
    } else {
      document.properties.set("readyState", new Unknown("Document readiness after script startup depends on unobserved load timing."))
    }
  }

  private documentObject(realm: Realm): EventTargetValue {
    const existing = this.documents.get(realm)
    if (existing !== undefined) return existing
    const document = new EventTargetValue("Document")
    document.properties.set("readyState", scalar("loading"))
    document.properties.set("URL", scalar(origin + "/" + realm.path))
    document.properties.set("defaultView", realm.global)
    this.documents.set(realm, document)
    return document
  }

  private async *readyEvents(realm: Realm, source: Node, name: string): Run<void> {
    const document = this.documentObject(realm)
    if (name === "load") document.properties.set("readyState", scalar("complete"))
    if (name === "DOMContentLoaded" && document.has(name)) {
      const module = realm.modules.values().next().value
      if (module !== undefined) yield* dispatch(this.vm, document, name, this.vm.frame(realm, module.scope), source)
    }
    if ((realm.global as EventTargetValue).has(name)) yield* this.documentEvent(realm, name, source, { target: document })
  }

  private async *documentEvent(realm: Realm, name: string, node: Node, fields: Readonly<Record<string, Value>> = {}): Run<void> {
    const module = realm.modules.values().next().value
    if (module === undefined) return
    yield* dispatch(this.vm, realm.global as EventTargetValue, name, this.vm.frame(realm, module.scope), node, fields)
  }

  global(name: string, frame: Frame, _node: Node): Value | Unhandled {
    const realm = frame.realm
    const message = this.messages.global(name, realm)
    if (message !== unhandled) return message
    if (name === "localStorage" || name === "sessionStorage") return this.storage.area(name, realm)
    if (name === "document" && realm.type === "window") return this.documentObject(realm)
    if (name === "navigator") return this.navigator
    if (name === "indexedDB") return this.idb.factory
    if (name === "location") {
      const value = new RecordValue("Location")
      value.properties.set("href", scalar(origin + "/" + realm.path))
      value.properties.set("origin", scalar(origin))
      return value
    }
    if (name === "AbortController" || name === "AbortSignal") return new Builtin(name)
    if (name === "crypto") return new Builtin("crypto")
    if (name === "fetch") return new Builtin("fetch", this.network)
    if (
      ["Worker", "SharedWorker", "MessageChannel", "MessagePort", "Atomics", "structuredClone", "setTimeout", "clearTimeout", "queueMicrotask"].includes(name) ||
      constructors.has(name)
    ) {
      if (name === "SharedArrayBuffer" && !this.memory.isolated) return undef
      return new Builtin(name)
    }
    return unhandled
  }

  async *get(target: Value, key: string, node: Node, frame: Frame): Run<Value | Unhandled> {
    const signal = this.signals.get(target, key)
    if (signal !== unhandled) return signal
    const fromMemory = yield* this.memory.get(target, key, node)
    if (fromMemory !== unhandled) return fromMemory
    const storage = yield* this.storage.get(target, key, node, frame)
    if (storage !== unhandled) return storage
    const locks = this.locks.get(target, key)
    if (locks !== unhandled) return locks
    const idb = this.idb.get(target, key, node)
    if (idb !== unhandled) return idb
    const message = this.messages.get(target, key)
    if (message !== unhandled) return message
    const event = eventGet(target, key)
    if (event !== unhandled) return event
    const realm = target instanceof RecordValue ? this.messages.globals.get(target) : undefined
    if (realm !== undefined) {
      const fromGlobal = this.global(key, { ...frame, realm }, node)
      if (fromGlobal !== unhandled) return fromGlobal
    }
    return unhandled
  }

  async *set(target: Value, key: string, value: Value, node: Node, frame: Frame): Run<boolean> {
    if (key === "onload" && this.isDocumentTarget(target, frame.realm)) this.requireLoadTiming(frame.realm, node)
    if (yield* this.memory.set(target, key, value, node)) return true
    if (yield* this.storage.set(target, key, value, node, frame)) return true
    this.messages.set(target, key)
    if (target instanceof EventTargetValue && this.messages.globals.has(target) && !key.startsWith("on"))
      throw new Opaque(node, "Writes to browser global objects can replace platform APIs.")
    return false
  }

  async *call(target: Builtin, args: readonly Value[], receiver: Value, node: Node, frame: Frame, constructing: boolean): Run<Value | Unhandled> {
    const vm = this.vm
    const name = target.name
    const signal = yield* this.signals.call(target, receiver, args, node, frame, vm, constructing)
    if (signal !== unhandled) return signal
    if (constructing) {
      const worker = this.messages.construct(name, args, node, frame, vm)
      return worker === unhandled ? yield* this.memory.construct(name, args, node) : worker
    }
    if (constructors.has(name) || name === "Worker" || name === "SharedWorker" || name === "MessageChannel")
      throw new ScriptThrow(undefined, "TypeError", `${name} must be invoked as a constructor`)
    const blocking = this.idb.blockingHandlers.get(target)
    if (blocking !== undefined) {
      const event = args[0] ?? undef
      return yield* vm.invoke(blocking.blocking, [prop(event, "oldVersion"), prop(event, "newVersion"), event], undef, node, blocking.frame)
    }
    if (name === "global.addEventListener" || name === "global.removeEventListener") {
      if (name === "global.addEventListener" && string(args[0] ?? undef, node) === "load") this.requireLoadTiming(frame.realm, node)
      const mapped = new Builtin("event-target." + name.slice("global.".length), target.receiver)
      return eventCall(mapped, target.receiver ?? receiver, args, node, vm)
    }
    if (name === "event-target.addEventListener" && this.isDocumentTarget(receiver, frame.realm) && string(args[0] ?? undef, node) === "load")
      this.requireLoadTiming(frame.realm, node)
    const event = eventCall(target, receiver, args, node, vm)
    if (event !== unhandled) return event
    const message = yield* this.messages.call(target, receiver, args, node, frame, vm)
    if (message !== unhandled) return message
    const atomic = yield* this.atomics.call(target, args, node, frame.realm)
    if (atomic !== unhandled) return atomic
    const memory = yield* this.memory.call(target, receiver, args, node)
    if (memory !== unhandled) return memory
    const idb = this.idb.call(target, receiver, args, node, frame, vm)
    if (idb !== unhandled) return idb
    const locks = this.locks.call(target, receiver, args, node, frame, vm)
    if (locks !== unhandled) return locks
    const storage = yield* this.storage.call(target, receiver, args, node, frame)
    if (storage !== unhandled) return storage
    if (name === "setTimeout" || name === "clearTimeout" || name === "queueMicrotask") return this.timer(name, args, node, frame)
    if (name === "fetch" || name === "crypto.subtle.digest") return this.external(name, args, node, frame)
    return unhandled
  }

  private isDocumentTarget(value: Value, realm: Realm): boolean {
    return realm.type === "window" && (value === realm.global || value === this.documents.get(realm))
  }

  private requireLoadTiming(realm: Realm, node: Node): void {
    if (realm.type === "window" && realm.initialized && !this.availableLoad.has(realm)) throw new Opaque(node, "A late load listener requires exact document load timing.")
  }

  private timer(name: string, args: readonly Value[], node: Node, frame: Frame): Value {
    const first = args[0] ?? undef
    const realm = frame.realm
    const vm = this.vm
    if (name === "clearTimeout") {
      const id = Number(raw(first, node))
      const timer = this.timers.find((item) => item.id === id && item.realm === realm)
      if (timer !== undefined) timer.done = true
      return undef
    }
    if (!vm.callable(first)) throw new Opaque(node, "Timer or microtask needs an ordinary callable, not dynamic code.")
    if (name === "queueMicrotask") {
      this.schedule.microtask(realm, "Run queued microtask", async function* () {
        yield* vm.invoke(first, [], undef, node, frame)
      })
      return undef
    }
    const delayValue = raw(args[1] ?? undef, node)
    if (typeof delayValue === "bigint") throw new ScriptThrow(undefined, "TypeError", "Timer delay must be numeric")
    const delay = Math.max(0, Number(delayValue) | 0)
    const timer: Timer = { id: this.timers.length + 1, realm, delay, done: false }
    this.timers.push(timer)
    this.schedule.task(
      realm,
      "Run timer callback",
      "timer:" + timer.id,
      async function* () {
        if (timer.done) return
        timer.done = true
        yield* vm.invoke(first, args.slice(2), realm.global, node, frame)
      },
      { ready: () => timer.done || this.timers.every((other) => other.id >= timer.id || other.realm !== realm || other.done || other.delay > delay) }
    )
    return scalar(timer.id)
  }

  private external(name: string, args: readonly Value[], node: Node, frame: Frame): Value {
    const result = new Future()
    const schedule = this.schedule
    const url = name === "fetch" ? string(args[0] ?? undef, node) : ""
    if (name === "fetch") {
      try {
        void new URL(url, origin + "/" + frame.realm.path)
      } catch {
        throw new ScriptThrow(undefined, "TypeError", "Invalid request URL")
      }
    }
    schedule.note("Start asynchronous " + name, node)
    schedule.task(frame.realm, "Deliver " + name + " completion", name, () => {
      const success = schedule.pick([true, false])
      if (success) schedule.resolve(result, new Unknown(`The actual result of ${name} is outside the projected host.`))
      else schedule.settle(result, { ok: false, error: new ScriptThrow(undefined, name === "fetch" ? "TypeError" : "OperationError") })
    })
    return result
  }

  private storageEvent(realm: Realm, area: RecordValue, key: string | null, previous: string | null, value: string | null): void {
    const scope = storageScope(area)
    if (scope === undefined) return
    for (const target of this.messages.realms) {
      if (target === realm || target.type !== "window" || (scope.kind === "sessionStorage" && target.session !== scope.session)) continue
      const targetArea = this.storage.existing(scope.kind, target)
      if (targetArea === undefined) continue
      const node = target.modules.values().next().value?.source
      if (node === undefined) continue
      this.schedule.task(target, "Broadcast storage change", "storage-event", () =>
        this.documentEvent(target, "storage", node, {
          key: scalar(key),
          oldValue: scalar(previous),
          newValue: scalar(value),
          storageArea: targetArea,
          url: scalar(origin + "/" + realm.path),
        })
      )
    }
  }

  projections(): Projection[] {
    return [
      ...this.memory.transfer.observations,
      ...raceProjections(this.memory.events),
      ...this.atomics.projections(),
      ...this.idb.projections(),
      ...this.locks.projections(),
      ...this.storage.rows,
    ]
  }
}
