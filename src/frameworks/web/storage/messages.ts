import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import { EventTargetValue, dispatch } from "./events"
import { Opaque, TRANSFER } from "./model"
import type { Memory } from "./memory"
import { origin, relativeUrl, type DocumentPlan, type Project } from "./source"
import { UrlValue } from "./standard"
import { Builtin, ListValue, RecordValue, ScriptThrow, isScalar, prop, scalar, string, undef, type Realm, type Run, type Value } from "./values"
import { unhandled, type Frame, type Unhandled, type Vm } from "./vm"

class WorkerHandle extends EventTargetValue {
  terminated = false

  constructor(
    readonly id: number,
    readonly owner: Realm,
    readonly worker: Realm
  ) {
    super("Worker")
  }
}

class Port extends EventTargetValue {
  started = false
  closed = false
  peer?: Port

  constructor(
    readonly id: number,
    readonly realm: Realm
  ) {
    super("MessagePort")
  }
}

export class Messages {
  readonly peers = new Map<Realm, WorkerHandle>()
  readonly realms: Realm[] = []
  readonly globals = new Map<RecordValue, Realm>()
  readonly openers = new Map<Realm, Realm>()
  readonly frames = new Map<Realm, Realm>()
  readonly memory: Memory
  readonly shared = new Map<string, { readonly realm: Realm; readonly module: boolean }>()
  private nextIdentity = 1

  constructor(
    readonly project: Project,
    memory: Memory,
    readonly startDocument: (realm: Realm, document: DocumentPlan, node: Node, vm: Vm) => void,
    readonly copySession: (source: Realm, destination: Realm) => void
  ) {
    this.memory = memory
  }

  realm(type: Realm["type"], path: string, agent?: number, cluster?: number, session?: number): Realm {
    const id = this.nextIdentity++
    if (this.realms.length >= 10)
      throw new Opaque(this.project.df.getSourceFile(path) ?? this.project.df.program.getSourceFiles().at(-1)!, "Browser execution reached the ten-context bound.")
    const global = new EventTargetValue(type === "window" ? "Window" : type === "shared-worker" ? "SharedWorkerGlobalScope" : "DedicatedWorkerGlobalScope")
    const realm: Realm = {
      id,
      agent: agent ?? this.memory.schedule.addAgent(),
      cluster: cluster ?? id,
      type,
      path,
      session: session ?? id,
      modules: new Map(),
      global,
      initialized: false,
    }
    this.realms.push(realm)
    this.globals.set(global, realm)
    return realm
  }

  global(name: string, realm: Realm): Value | Unhandled {
    if (name === "globalThis" || name === "self") return realm.global
    if (name === "window" && realm.type === "window") return realm.global
    if (name === "opener" && realm.type === "window") return this.openers.get(realm)?.global ?? scalar(null)
    if (name === "parent" && realm.type === "window") return (this.frames.get(realm) ?? realm).global
    if (name === "top" && realm.type === "window") {
      let top = realm
      while (this.frames.has(top)) top = this.frames.get(top)!
      return top.global
    }
    if (name === "crossOriginIsolated") return scalar(this.memory.isolated)
    if ((name === "open" && realm.type === "window") || (name === "postMessage" && realm.type !== "shared-worker")) return new Builtin("global." + name, realm.global)
    if (name === "addEventListener" || name === "removeEventListener") return new Builtin("global." + name, realm.global)
    return unhandled
  }

  get(value: Value, key: string): Value | Unhandled {
    if (value instanceof WorkerHandle && (key === "postMessage" || key === "terminate")) return new Builtin("worker." + key, value)
    if (value instanceof Port && (key === "postMessage" || key === "start" || key === "close")) return new Builtin("port." + key, value)
    return unhandled
  }

  set(target: Value, key: string): void {
    if (target instanceof Port && key === "onmessage") target.started = true
  }

  construct(name: string, args: readonly Value[], node: Node, frame: Frame, vm: Vm): Value | Unhandled {
    if (name === "MessageChannel") {
      const first = new Port(this.nextIdentity++, frame.realm)
      const second = new Port(this.nextIdentity++, frame.realm)
      first.peer = second
      second.peer = first
      const result = new RecordValue("MessageChannel")
      result.properties.set("port1", first)
      result.properties.set("port2", second)
      return result
    }
    if (name !== "Worker" && name !== "SharedWorker") return unhandled
    const source = args[0] ?? undef
    const url = source instanceof UrlValue ? source.url.href : string(source, node)
    // String URLs are relative to the document. URL(import.meta.url) carries
    // the resolved module URL through aliases and helper calls.
    const path = this.project.asset(frame.realm.path, url)
    if (path === undefined) throw new Opaque(node, "The worker's local entry script is unavailable.")
    const options = args[1] ?? undef
    const type = prop(options, "type")
    const module = isScalar(type) && type.raw === "module"
    if (isScalar(type) && type.raw !== undefined && type.raw !== "module" && type.raw !== "classic") throw new ScriptThrow(undefined, "TypeError", "Invalid Worker type")
    const credentials = prop(options, "credentials")
    if (isScalar(credentials) && credentials.raw !== undefined && !["omit", "same-origin", "include"].includes(String(credentials.raw)))
      throw new ScriptThrow(undefined, "TypeError", "Invalid Worker credentials")
    if (name === "SharedWorker") {
      const sharedName = isScalar(options) && options.raw !== undefined ? string(options, node) : string(prop(options, "name"), node)
      return this.sharedWorker(path, sharedName, module, frame, node, vm)
    }
    const worker = this.realm("dedicated-worker", path, undefined, frame.realm.cluster)
    const handle = new WorkerHandle(this.nextIdentity++, frame.realm, worker)
    this.peers.set(worker, handle)
    const clock = this.memory.schedule.stamp()
    this.memory.schedule.note("Start a dedicated worker", node, { path, worker: worker.id, agent: worker.agent })
    this.memory.schedule.task(
      worker,
      "Evaluate dedicated worker script",
      "worker-start",
      async function* () {
        if (handle.terminated) return
        yield* vm.module(path, worker, module)
        worker.initialized = true
      },
      { clock }
    )
    return handle
  }

  private sharedWorker(path: string, name: string, module: boolean, frame: Frame, node: Node, vm: Vm): RecordValue {
    const key = JSON.stringify([path, name])
    const schedule = this.memory.schedule
    const existing = this.shared.get(key)
    const realm = existing?.realm ?? this.realm("shared-worker", path)
    if (existing !== undefined && existing.module !== module) throw new Opaque(node, "SharedWorker clients disagree about the script type.")
    if (existing === undefined) {
      this.shared.set(key, { realm, module })
      schedule.task(
        realm,
        "Evaluate shared worker script",
        "worker-start",
        async function* () {
          yield* vm.module(path, realm, module)
          realm.initialized = true
        },
        { clock: schedule.stamp() }
      )
    }
    const client = new Port(this.nextIdentity++, frame.realm)
    const worker = new Port(this.nextIdentity++, realm)
    client.peer = worker
    worker.peer = client
    schedule.task(
      realm,
      "Connect client to shared worker",
      "worker-connect",
      async function* () {
        const event = { ports: new ListValue([worker]), source: worker, data: scalar("") }
        yield* dispatch(vm, realm.global as EventTargetValue, "connect", vm.frame(realm, frame.scope), node, event)
      },
      { ready: () => realm.initialized, clock: schedule.stamp() }
    )
    const handle = new RecordValue("SharedWorker")
    handle.properties.set("port", client)
    return handle
  }

  startFrame(owner: Realm, path: string, node: Node, vm: Vm): void {
    const document = this.project.documents.get(path)
    if (document === undefined) throw new Opaque(node, "The same-origin iframe document is unavailable.")
    const frame = this.realm("window", path, owner.agent, owner.cluster, owner.session)
    this.frames.set(frame, owner)
    this.memory.schedule.note("Load same-origin iframe", node, { path, context: frame.id, agent: frame.agent, session: frame.session })
    this.startDocument(frame, document, node, vm)
  }

  private open(args: readonly Value[], receiver: Realm, frame: Frame, node: Node, vm: Vm): Value {
    const first = args[0] ?? undef
    const request = first instanceof UrlValue ? first.url.href : string(first, node)
    const referent = relativeUrl(receiver.path, request)
    const document = referent === undefined ? undefined : this.project.documents.get(referent)
    if (document === undefined) throw new Opaque(node, "The opened same-origin document is unavailable.", undefined)
    const alias = args[1] === undefined ? "_blank" : string(args[1], node).toLowerCase()
    if (alias !== "" && alias !== "_blank") throw new Opaque(node, "Window.open navigation or named reuse requires browsing-context lifetime semantics.")
    const named = args[2] === undefined ? "" : string(args[2], node).toLowerCase()
    const fields = named
      .replaceAll("\t", " ")
      .replaceAll("\n", " ")
      .replaceAll("\r", " ")
      .split(",")
      .map((item) => item.trim())
    const enabled = (trait: string): boolean =>
      fields.some((field) => {
        const [key, value] = field.split("=").map((part) => part.trim())
        return key === trait && (value === undefined || value === "yes" || value === "true" || (Number(value) !== 0 && Number.isFinite(Number(value))))
      })
    const detached = enabled("noopener") || enabled("noreferrer")
    const next = this.realm("window", document.path, detached ? undefined : receiver.agent, detached ? undefined : receiver.cluster)
    if (!detached) {
      this.openers.set(next, frame.realm)
      this.copySession(frame.realm, next)
    }
    this.memory.schedule.note("Open another browsing context", node, { path: document.path, context: next.id, agent: next.agent, noopener: detached })
    this.startDocument(next, document, node, vm)
    return detached ? scalar(null) : next.global
  }

  async *call(target: Builtin, receiver: Value, args: readonly Value[], node: Node, frame: Frame, vm: Vm): Run<Value | Unhandled> {
    const name = target.name
    if (name === "structuredClone" || name === "global.structuredClone") {
      const options = args[1] ?? undef
      const transfer = prop(options, "transfer")
      return this.memory.transfer.clone(args[0] ?? undef, transfer, node, this.memory.isolated, frame.realm.agent)
    }
    if (!name.startsWith("worker.") && !name.startsWith("port.") && !name.startsWith("global.")) return unhandled
    const owner = target.receiver
    const receiverRealm = owner instanceof RecordValue ? this.globals.get(owner) : undefined
    if (name.startsWith("global.") && receiverRealm === undefined) return unhandled
    const actual = receiverRealm !== undefined && isScalar(receiver) && receiver.raw === undefined ? owner : receiver
    if (owner === undefined || owner !== actual) throw new ScriptThrow(undefined, "TypeError", "Illegal Worker, Window or MessagePort invocation")
    if (name === "global.open" && receiverRealm !== undefined) return this.open(args, receiverRealm, frame, node, vm)
    if (name === "worker.terminate" && owner instanceof WorkerHandle) {
      if (!owner.worker.initialized) owner.terminated = true
      else throw new Opaque(node, "Worker termination after startup requires cancelling its queued and running jobs.")
      return undef
    }
    if (owner instanceof Port && (name === "port.start" || name === "port.close")) {
      if (name === "port.start") owner.started = true
      else owner.closed = true
      return undef
    }
    if (name !== "global.postMessage" && name !== "worker.postMessage" && name !== "port.postMessage") return unhandled
    if (args.length === 0) throw new ScriptThrow(undefined, "TypeError", "postMessage requires a message")
    const data = args[0]!
    const from = frame.realm
    let realm: Realm
    let endpoint: EventTargetValue
    let queue: string
    let ready: () => boolean
    let transfers = args[1] ?? undef
    let targetOrigin: string | undefined
    let suppress = (): boolean => false
    let source: Value = scalar(null)
    if (owner instanceof WorkerHandle) {
      realm = owner.worker
      endpoint = realm.global as EventTargetValue
      queue = "worker-port:" + owner.id
      ready = () => realm.initialized || owner.terminated
      suppress = () => owner.terminated
    } else if (owner instanceof Port) {
      const peer = owner.peer
      if (peer === undefined) return undef
      realm = peer.realm
      endpoint = peer
      queue = "message-port:" + peer.id
      ready = () => peer.started || peer.closed
      suppress = () => peer.closed || owner.closed
    } else if (receiverRealm?.type === "dedicated-worker") {
      const handle = this.peers.get(receiverRealm)
      if (handle === undefined) throw new Opaque(node, "The worker's parent connection is unresolved.", TRANSFER)
      realm = handle.owner
      endpoint = handle
      queue = "worker-parent-port:" + handle.id
      ready = () => true
      suppress = () => handle.terminated
    } else if (receiverRealm !== undefined && owner instanceof EventTargetValue) {
      realm = receiverRealm
      endpoint = owner
      queue = "window-message"
      ready = () => realm.initialized
      const options = args[1] ?? undef
      targetOrigin = isScalar(options) && options.raw !== undefined ? string(options, node) : string(prop(options, "targetOrigin"), node)
      if (targetOrigin !== "/" && targetOrigin !== "*" && targetOrigin !== "undefined") {
        try {
          targetOrigin = new URL(targetOrigin, origin).origin
        } catch {
          throw new ScriptThrow(undefined, "SyntaxError", "Invalid targetOrigin")
        }
      }
      transfers = isScalar(options) ? (args[2] ?? undef) : prop(options, "transfer")
      source = from.global
    } else return unhandled
    const clone = this.memory.transfer.message(data, transfers, node, this.memory.isolated, realm.agent, realm.cluster === from.cluster)
    const clock = this.memory.schedule.stamp()
    if (targetOrigin !== undefined && !["*", "/", "undefined", origin].includes(targetOrigin)) return undef
    this.memory.schedule.note("Post a structured message", node, { from: from.id, to: realm.id, queue })
    this.memory.schedule.task(
      realm,
      "Dispatch posted message",
      queue,
      async function* () {
        if (suppress()) return
        yield* dispatch(vm, endpoint, clone.rejected ? "messageerror" : "message", vm.frame(realm, frame.scope), node, {
          data: clone.value,
          origin: scalar(origin),
          source,
          ports: new ListValue([]),
        })
      },
      { clock, ready }
    )
    if (realm.agent !== from.agent) yield { kind: "pause" }
    return undef
  }
}
