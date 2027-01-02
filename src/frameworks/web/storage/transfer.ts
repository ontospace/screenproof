import type { Node } from "../../../lang/ts"
import { Opaque, TRANSFER, seq, siteOf, type Projection } from "./model"
import { Block, BufferValue, CanvasValue, View } from "./memory-values"
import type { Scheduler } from "./scheduler"
import { ListValue, RecordValue, ScriptThrow, isScalar, prop, readsOf, undef, withReads, type Value } from "./values"

interface TransferEvent {
  readonly action: "Moved" | "Used"
  readonly object: number
  readonly operation: string
  readonly site: ReturnType<typeof siteOf>
}

export interface CloneMemory {
  readonly schedule: Scheduler
  next(): number
  newBlock(length: number, shared: boolean): Block
}

export class Transfers {
  readonly events: TransferEvent[] = []
  readonly observations: Projection[] = []

  constructor(readonly memory: CloneMemory) {}

  use(object: BufferValue | CanvasValue, operation: string, node: Node): void {
    if (object instanceof BufferValue && object.block.shared) return
    const event: TransferEvent = { action: "Used", object: object.nativeIdentity!, operation, site: siteOf(node) }
    const related = this.events.filter((prior) => prior.object === event.object)
    this.events.push(event)
    this.observations.push({
      rule: TRANSFER,
      site: event.site,
      property: "The sender object is attached at this operation.",
      violation: "This operation uses a sender object after its backing data was transferred.",
      formula: "AttachedFor(" + event.object + ", " + seq(this.events.filter((prior) => prior.action === "Moved").map((prior) => `Moved(${prior.object})`)) + ")",
      witness: { object: event.object, operation, detached: object.detached, history: [...related, event] },
    })
  }

  clone(data: Value, rawTransfer: Value, node: Node, isolated: boolean, targetAgent: number): Value {
    return this.message(data, rawTransfer, node, isolated, targetAgent, true).value
  }

  message(data: Value, rawTransfer: Value, node: Node, isolated: boolean, targetAgent: number, insideCluster: boolean): { value: Value; rejected: boolean } {
    const transfer = rawTransfer instanceof ListValue ? rawTransfer : prop(rawTransfer, "transfer")
    if (!(transfer instanceof ListValue) && !(isScalar(transfer) && transfer.raw === undefined)) throw new Opaque(node, "The transfer list is not a resolved sequence.", TRANSFER)
    const moved = new Set<BufferValue | CanvasValue>()
    const copies = new Map<Value, Value>()
    for (const item of transfer instanceof ListValue ? transfer.elements : []) {
      if (!(item instanceof BufferValue) && !(item instanceof CanvasValue)) throw new Opaque(node, "An unsupported object is in the transfer list.", TRANSFER)
      if ((item instanceof BufferValue && item.block.shared) || moved.has(item)) throw new ScriptThrow(undefined, "DataCloneError", "Invalid or duplicate transferable")
      this.use(item, "transfer", node)
      if (item.detached || (item instanceof CanvasValue && item.context !== undefined)) throw new ScriptThrow(undefined, "DataCloneError", "Cannot transfer this object")
      moved.add(item)
    }

    const shared = new Set<Block>()
    const copy = (value: Value, depth: number): Value => {
      if (isScalar(value)) {
        if (value.weak) throw new Opaque(node, "A message payload depends on an unresolved weak-memory read.")
        return value
      }
      const prior = copies.get(value)
      if (prior !== undefined) return prior
      if (depth > 24) throw new Opaque(node, "Structured serialization reached the 24-level graph bound.")
      if (value instanceof BufferValue) {
        if (value.detached) throw new ScriptThrow(undefined, "DataCloneError", "Cannot clone a detached buffer")
        if (value.block.shared && !isolated) throw new ScriptThrow(undefined, "DataCloneError", "Shared allocation requires cross-origin isolation")
        if (value.block.shared) shared.add(value.block)
        const block = value.block.shared || moved.has(value) ? value.block : this.memory.newBlock(value.block.size, false)
        if (block !== value.block) new Uint8Array(block.bytes).set(new Uint8Array(value.block.bytes))
        const result = new BufferValue(block, this.memory.next())
        copies.set(value, result)
        return result
      }
      if (value instanceof View) {
        const buffer = copy(value.buffer, depth + 1)
        if (!(buffer instanceof BufferValue)) throw new Error("A view clone must refer to a cloned buffer.")
        const view = new View(buffer, value.type, value.offset, value.length, this.memory.next())
        copies.set(value, view)
        return view
      }
      if (value instanceof CanvasValue) {
        if (!moved.has(value)) throw new ScriptThrow(undefined, "DataCloneError", "OffscreenCanvas must be transferred")
        const canvas = new CanvasValue(value.width, value.height, this.memory.next())
        copies.set(value, canvas)
        return canvas
      }
      if (value instanceof ListValue) {
        const list = new ListValue([])
        copies.set(value, list)
        for (const item of value.elements) list.elements.push(copy(item, depth + 1))
        for (const [key, item] of value.properties) list.properties.set(key, copy(item, depth + 1))
        return withReads(list, readsOf(value))
      }
      if (value instanceof RecordValue && value.type === "object") {
        const record = new RecordValue()
        copies.set(value, record)
        for (const [key, item] of value.properties) record.properties.set(key, copy(item, depth + 1))
        return withReads(record, readsOf(value))
      }
      throw new Opaque(node, "Structured serialization contains an unsupported object or function.")
    }
    const cloned = copy(data ?? undef, 0)
    for (const resource of moved) {
      resource.detached = true
      if (resource instanceof CanvasValue) {
        resource.width = 0
        resource.height = 0
      }
      const event: TransferEvent = { action: "Moved", object: resource.nativeIdentity!, operation: "structured transfer", site: siteOf(node) }
      this.events.push(event)
      this.memory.schedule.note("Detach sender object", node, { object: resource.nativeIdentity })
    }
    // Serializing and detaching happen in the sender before the target
    // attempts deserialization in its own agent cluster.
    if (!insideCluster && shared.size > 0) return { value: undef, rejected: true }
    for (const block of shared) block.agents.add(targetAgent)
    return { value: cloned, rejected: false }
  }
}
