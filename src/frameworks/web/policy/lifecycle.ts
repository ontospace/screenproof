import type { Node } from "../../../lang/ts"
import type { EventTargetValue } from "../nav/events"
import { Boundary } from "../nav/model"
import { BFCACHE, term, textTerm, type PolicySink } from "./model"
import type { BfcacheOptions } from "./options"

type ResourceKind = "Endpoint" | "Socket"
type Transition =
  | { readonly kind: "Restore" }
  | { readonly kind: "Begin"; readonly id: number; readonly resource: string; readonly type: ResourceKind }
  | { readonly kind: "OpenSocket"; readonly id: number }
  | { readonly kind: "Respond"; readonly id: number; readonly status: number }
  | { readonly kind: "Disconnect"; readonly id: number }

const transitionTerm = (step: Transition): string => {
  switch (step.kind) {
    case "Restore":
      return "Restore"
    case "Begin":
      return term("Begin", step.id, textTerm(step.resource), step.type)
    case "OpenSocket":
      return term("OpenSocket", step.id)
    case "Respond":
      return term("Respond", step.id, step.status)
    case "Disconnect":
      return term("Disconnect", step.id)
  }
}

type Listener = NonNullable<ReturnType<EventTargetValue["listeners"]["get"]>>[number]

interface UnloadEvent {
  readonly kind: "RegisterUnload" | "RemoveUnload" | "AbortUnload"
  readonly id: number
}

interface Registration {
  readonly id: number
  active: boolean
  readonly listener: Listener
  readonly target: EventTargetValue
  readonly node: Node
}

interface Socket {
  readonly url: string
  readonly node: Node
  open: boolean
}

export class Lifecycle {
  private readonly log: Transition[] = []
  private readonly registrations = new Map<Listener, Registration>()
  private readonly unloadLog: UnloadEvent[] = []
  private readonly sockets = new Map<number, Socket>()
  private readonly initialEndpoints = new Map<string, Node>()
  private readonly requiredSockets = new Map<string, { nodes: Node[] }>()
  private didRestore = false
  private nextId = 0

  constructor(
    readonly options: BfcacheOptions,
    private readonly sink: PolicySink
  ) {}

  syncUnload(target: EventTargetValue, node: Node): void {
    const installed = target.listeners.get("unload") ?? []
    for (const listener of installed) {
      if (this.registrations.has(listener)) continue
      const id = this.registrations.size + 1
      this.registrations.set(listener, { id, active: true, listener, target, node })
      this.unloadLog.push({ kind: "RegisterUnload", id })
    }
    for (const record of this.registrations.values()) {
      if (record.target !== target || !record.active) continue
      const removed = !installed.includes(record.listener)
      const aborted = record.listener.signal?.aborted === true
      if (removed || aborted) {
        record.active = false
        this.unloadLog.push({ kind: removed ? "RemoveUnload" : "AbortUnload", id: record.id })
      }
    }
  }

  endpoint(url: string, node: Node): number {
    const id = ++this.nextId
    if (this.options.endpoints.has(url)) {
      if (!this.didRestore) this.initialEndpoints.set(url, node)
      this.log.push({ kind: "Begin", id, type: "Endpoint", resource: url })
    }
    return id
  }

  socket(url: string, node: Node): number {
    const id = ++this.nextId
    this.sockets.set(id, { url, node, open: false })
    this.log.push({ kind: "Begin", id, type: "Socket", resource: url })
    return id
  }

  opened(id: number): void {
    const socket = this.sockets.get(id)
    if (!socket) throw new Boundary("The WebSocket connection identity was lost before open.")
    socket.open = true
    this.log.push({ kind: "OpenSocket", id })
  }

  close(id: number): void {
    const socket = this.sockets.get(id)
    if (!socket) throw new Boundary("The WebSocket connection identity was lost before close.")
    socket.open = false
    this.log.push({ kind: "Disconnect", id })
  }

  complete(url: string, id: number, status: number): void {
    if (this.options.endpoints.has(url)) this.log.push({ kind: "Respond", id, status })
  }

  leaving(): boolean {
    let blocks = false
    for (const { target, node } of this.registrations.values()) this.syncUnload(target, node)
    if (this.unloadLog.length > 64) throw new Boundary("The BFCache listener projection exceeded 64 registration transitions.")
    const registrations = this.unloadLog.reduce((state, event) => term("AdvanceUnload", state, term(event.kind, event.id)), "{}")
    for (const { id, active: registered, target, node } of this.registrations.values()) {
      const profile = this.options.unloadBlocks
      if (profile === undefined) {
        this.sink.issue(BFCACHE, node, "Declare whether remaining unload listeners block BFCache for the selected profile.")
        if (registered) blocks = true
        continue
      }
      this.sink.observe(
        BFCACHE,
        node,
        "unload registration",
        term("UnloadRegistrationConforms", profile, registrations, id),
        "The final unload registration state matches the declared BFCache eligibility requirement.",
        "An unload listener remains registered at navigation and blocks BFCache in the declared profile.",
        { transition: "leaving", target: target.type, listener: id, registered, unloadBlocksBfcache: profile, registrations: this.unloadLog.slice() }
      )
      blocks ||= profile && registered
    }
    if (!this.options.restoreDeclared && !blocks) {
      for (const node of this.initialEndpoints.values()) this.sink.issue(BFCACHE, node, "Declare a BFCache restoration scenario for the tracked endpoint.")
      for (const socket of this.sockets.values()) if (socket.open) this.sink.issue(BFCACHE, socket.node, "Declare a BFCache restoration scenario for the open WebSocket.")
    }
    if (!this.options.restore || blocks) return false
    for (const socket of this.sockets.values()) {
      if (!socket.open) continue
      if (this.options.socketsBlock === undefined) {
        this.sink.issue(BFCACHE, socket.node, "Declare whether open WebSockets block BFCache in the selected profile.")
        return false
      }
      if (this.options.socketsBlock) return false
      if (this.options.socketNeedsReconnect === undefined) {
        this.sink.issue(BFCACHE, socket.node, "Declare how an open WebSocket behaves across BFCache restoration.")
        return false
      }
      if (this.options.socketNeedsReconnect) {
        const required = this.requiredSockets.get(socket.url) ?? { nodes: [] }
        required.nodes.push(socket.node)
        this.requiredSockets.set(socket.url, required)
      }
    }
    return true
  }

  restore(): void {
    this.didRestore = true
    this.log.push({ kind: "Restore" })
  }

  finish(): void {
    if (!this.didRestore) return
    if (this.log.length > 64) throw new Boundary("The BFCache resource projection exceeded 64 lifecycle transitions.")
    const rows = [
      ...[...this.initialEndpoints].map(([url, node]) => ({ url, node, kind: "Endpoint" as const, minimum: 1 })),
      ...[...this.requiredSockets].flatMap(([url, { nodes }]) => nodes.map((node) => ({ url, node, kind: "Socket" as const, minimum: nodes.length }))),
    ]
    for (const { url, node, kind, minimum } of rows) {
      const resource = textTerm(url)
      // Emit each host transition. The kernel owns the tracked and ready sets,
      // and chooses which completed attempts count for this resource and epoch.
      const state = this.log.reduce((before, event) => term("AdvanceFreshness", before, transitionTerm(event), resource, kind), "WaitingForRestore")
      this.sink.observe(
        BFCACHE,
        node,
        `restore ${kind} ${url}`,
        term("FreshAfterRestore", state, minimum),
        "The tracked resource successfully refreshes after the modeled BFCache restoration.",
        "The tracked resource does not successfully refresh after the modeled BFCache restoration.",
        { resource: url, kind, minimum, transitions: this.log.slice(), restoreEvent: { type: "pageshow", persisted: true } }
      )
    }
  }
}
