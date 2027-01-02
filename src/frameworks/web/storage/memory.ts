import type { Node } from "../../../lang/ts"
import { RACE, TRANSFER, Opaque, seq, siteOf, type Projection } from "./model"
import {
  Block,
  BufferValue,
  CanvasValue,
  View,
  constructors,
  dataViewMethods,
  detachedError,
  initialValues,
  isIndex,
  nativeSize,
  sliceIndex,
  viewCount,
  viewWidth,
  typedNumber,
  type Element,
  type MemoryEvent,
  type Mode,
  type Order,
} from "./memory-values"
import type { Scheduler } from "./scheduler"
import { Transfers } from "./transfer"
import { unhandled, type Unhandled } from "./vm"
import { Builtin, ListValue, RecordValue, ScriptThrow, isScalar, propertyIndex, scalar, string, truth, undef, type Run, type Value } from "./values"

export class Memory {
  readonly transfer = new Transfers(this)
  readonly events: MemoryEvent[] = []
  private identity = 1

  constructor(
    readonly schedule: Scheduler,
    readonly isolated: boolean
  ) {}

  next(): number {
    return this.identity++
  }

  newBlock(length: number, shared: boolean): Block {
    const block = new Block(this.next(), length, shared)
    block.agents.add(this.schedule.agent)
    return block
  }

  event(view: View, node: Node, byte: number, size: number, mode: Mode, order: Order, value?: Element): MemoryEvent | undefined {
    const block = view.buffer.block
    if (!block.shared) return undefined
    const from = mode === "Write" ? [] : [...new Set(block.producers.slice(byte, byte + size).filter((item) => item !== undefined))]
    for (const producer of from) {
      if (order === "SeqCst" && producer.order === "SeqCst" && producer.start === byte && producer.size === size) this.schedule.merge(producer.clock)
    }
    const event: MemoryEvent = {
      id: this.events.length + 1,
      site: siteOf(node),
      agent: this.schedule.agent,
      block: block.id,
      start: byte,
      size,
      mode,
      order,
      noTear: order === "SeqCst" || view.noTear,
      clock: this.schedule.stamp(),
      readsFrom: from.map((item) => item.id),
      value: value?.toString(),
    }
    if (mode !== "Read") block.producers.fill(event, byte, byte + size)
    this.events.push(event)
    this.schedule.note(mode === "Read" ? "Read shared bytes" : mode === "Write" ? "Write shared bytes" : "Read and write shared bytes", node, {
      event: event.id,
      order,
      block: block.id,
      start: byte,
      size,
      readsFrom: from.map((item) => item.id),
      value: event.value,
    })
    return event
  }

  async *construct(name: string, args: readonly Value[], node: Node): Run<Value | Unhandled> {
    if (!constructors.has(name)) return unhandled
    const first = args[0] ?? undef
    if (name === "ArrayBuffer" || name === "SharedArrayBuffer") {
      if (args[1] !== undefined) throw new Opaque(node, "Resizable or growable buffers need length-tracking views.")
      if (name === "SharedArrayBuffer" && !this.isolated) throw new ScriptThrow(undefined, "ReferenceError", "SharedArrayBuffer is unavailable in this Window.")
      return new BufferValue(this.newBlock(nativeSize(first, node), name === "SharedArrayBuffer"), this.next())
    }
    if (name === "OffscreenCanvas") {
      return new CanvasValue(nativeSize(first, node), nativeSize(args[1] ?? undef, node), this.next())
    }
    const width = viewWidth(name)
    if (width === undefined) return unhandled
    if (first instanceof BufferValue) {
      this.transfer.use(first, "construct " + name, node)
      if (first.detached) throw detachedError()
      const offset = nativeSize(args[1] ?? undef, node)
      const remaining = first.block.size - offset
      const length = args[2] === undefined || (isScalar(args[2]) && args[2].raw === undefined) ? remaining / width : nativeSize(args[2], node)
      if (offset % width !== 0 || !Number.isInteger(length) || length < 0 || length * width > remaining)
        throw new ScriptThrow(undefined, "RangeError", "The byte offset or view length is invalid.")
      return new View(first, name, offset, length, this.next())
    }
    if (name === "DataView") throw new ScriptThrow(undefined, "TypeError", "DataView requires an ArrayBuffer.")
    if (first instanceof View && first.dataView) throw new Opaque(node, "A DataView is not an ordinary typed-array iterator.")
    const count = viewCount(first, node)
    const buffer = new BufferValue(this.newBlock(nativeSize(scalar(count * width), node), false), this.next())
    const view = new View(buffer, name, 0, count, this.next())
    if (first instanceof View) {
      this.transfer.use(first.buffer, "copy " + first.type, node)
      if (first.buffer.detached) throw detachedError()
      if (first.buffer.block.shared) {
        yield { kind: "pause" }
        for (let index = 0; index < first.length; index += 1) {
          const value = first.element(index)
          this.event(first, node, first.address(index), first.width, "Read", "Unordered", value)
          view.put(index, typedNumber(view, scalar(value), node))
        }
        if (first.buffer.block.agents.size > 1) throw new Opaque(node, "A typed-array copy may observe weak-memory values from another agent.", RACE)
        return view
      }
    }
    for (const [index, value] of initialValues(first).entries()) view.put(index, typedNumber(view, value, node))
    return view
  }

  async *get(target: Value, key: string, node: Node): Run<Value | Unhandled> {
    if (target instanceof BufferValue) {
      if (key === "byteLength") return scalar(target.detached ? 0 : target.block.size)
      if (key === "detached" && !target.block.shared) return scalar(target.detached)
      if (key === "slice") return new Builtin("buffer.slice", target)
    } else if (target instanceof CanvasValue) {
      if (key === "width" || key === "height") return scalar(target[key])
      if (["getContext", "transferToImageBitmap", "convertToBlob"].includes(key)) return new Builtin("canvas." + key, target)
    } else if (target instanceof View) {
      if (key === "buffer") return target.buffer
      if (key === "length" && !target.dataView) return scalar(target.buffer.detached ? 0 : target.length)
      if (key === "byteOffset" || key === "byteLength") {
        if (target.dataView) {
          this.transfer.use(target.buffer, target.type + "." + key, node)
          if (target.buffer.detached) throw detachedError()
        }
        return scalar(target.buffer.detached ? 0 : key === "byteOffset" ? target.offset : target.length * target.width)
      }
      if (target.dataView && dataViewMethods.has(key)) return new Builtin("dataview." + key, target)
      if (!target.dataView && ["set", "slice", "subarray", "at", "fill"].includes(key)) return new Builtin("view." + key, target)
      const index = target.dataView ? undefined : propertyIndex(key)
      if (index !== undefined) {
        this.transfer.use(target.buffer, target.type + " element read", node)
        if (target.buffer.detached || !isIndex(index, target.length)) return undef
        if (target.buffer.block.shared) yield { kind: "pause" }
        const value = target.element(index)
        this.event(target, node, target.address(index), target.width, "Read", "Unordered", value)
        return scalar(value, [], target.buffer.block.shared && target.buffer.block.agents.size > 1)
      }
    }
    return unhandled
  }

  async *set(target: Value, key: string, value: Value, node: Node): Run<boolean> {
    if (target instanceof CanvasValue && (key === "width" || key === "height")) {
      this.transfer.use(target, "OffscreenCanvas." + key + " assignment", node)
      if (target.detached) throw detachedError(true)
      target[key] = nativeSize(value, node)
      return true
    }
    if (!(target instanceof View) || target.dataView) return false
    const index = propertyIndex(key)
    if (index === undefined) return false
    const converted = typedNumber(target, value, node)
    this.transfer.use(target.buffer, target.type + " element write", node)
    if (target.buffer.detached || !isIndex(index, target.length)) return true
    if (target.buffer.block.shared) yield { kind: "pause" }
    target.put(index, converted)
    this.event(target, node, target.address(index), target.width, "Write", "Unordered", target.element(index))
    return true
  }

  async *call(target: Builtin, receiver: Value, args: readonly Value[], node: Node): Run<Value | Unhandled> {
    const name = target.name
    const first = args[0] ?? undef
    if (name === "ArrayBuffer.isView") return scalar(first instanceof View)
    if (!(target.receiver instanceof BufferValue || target.receiver instanceof View || target.receiver instanceof CanvasValue)) return unhandled
    if (!name.startsWith("buffer.") && !name.startsWith("dataview.") && !name.startsWith("view.") && !name.startsWith("canvas.")) return unhandled
    const owner = target.receiver
    if (owner !== receiver) throw new ScriptThrow(undefined, "TypeError", "Illegal invocation of a buffer or canvas method.")
    if (owner instanceof BufferValue && name === "buffer.slice") {
      this.transfer.use(owner, "ArrayBuffer.slice", node)
      if (owner.detached) throw detachedError()
      const begin = sliceIndex(first, owner.block.size, node)
      const end = Math.max(begin, sliceIndex(args[1] ?? undef, owner.block.size, node, owner.block.size))
      if (owner.block.shared && owner.block.agents.size > 1) throw new Opaque(node, "SharedArrayBuffer.slice requires a projected concurrent byte copy.", RACE)
      const copied = new BufferValue(this.newBlock(end - begin, owner.block.shared), this.next())
      new Uint8Array(copied.block.bytes).set(new Uint8Array(owner.block.bytes, begin, end - begin))
      return copied
    }
    if (owner instanceof CanvasValue) {
      this.transfer.use(owner, name, node)
      if (owner.detached) throw detachedError(true)
      if (name === "canvas.getContext") {
        const type = string(first, node)
        if (type !== "2d") throw new Opaque(node, `Canvas context '${type}' needs a native availability model.`, TRANSFER)
        if (owner.context !== undefined && owner.context !== type) return scalar(null)
        owner.context = type
        return new RecordValue("OffscreenCanvasRenderingContext2D")
      }
      if (name === "canvas.transferToImageBitmap") {
        if (owner.context === undefined) throw detachedError(true)
        return new RecordValue("ImageBitmap")
      }
      throw new Opaque(node, "Canvas blob serialization requires an image projection.", TRANSFER)
    }
    if (!(owner instanceof View)) return unhandled
    this.transfer.use(owner.buffer, name, node)
    if (owner.buffer.detached) throw detachedError()
    if (name.startsWith("dataview.")) return yield* this.dataView(owner, name.slice("dataview.".length), args, node)
    if (name === "view.at") {
      const number = Number(isScalar(first) ? first.raw : NaN)
      if (!isScalar(first)) throw new Opaque(node, "Relative typed array index needs primitive coercion.")
      const integer = Math.trunc(number || 0)
      const index = integer < 0 ? owner.length + integer : integer
      return yield* this.get(owner, String(index), node)
    }
    if (name === "view.subarray" || name === "view.slice") {
      const begin = sliceIndex(first, owner.length, node)
      const end = Math.max(begin, sliceIndex(args[1] ?? undef, owner.length, node, owner.length))
      if (name === "view.subarray") return new View(owner.buffer, owner.type, owner.address(begin), end - begin, this.next())
      const copy = yield* this.construct(owner.type, [scalar(end - begin)], node)
      if (!(copy instanceof View)) throw new Error("TypedArray.slice needs a typed array view.")
      for (let index = begin; index < end; index += 1) {
        const item = yield* this.get(owner, String(index), node)
        if (item === unhandled) throw new Error("A typed view must handle integer indices.")
        if (isScalar(item) && item.weak) throw new Opaque(node, "A typed-array copy may observe weak-memory values from another agent.", RACE)
        copy.put(index - begin, typedNumber(copy, item, node))
      }
      return copy
    }
    if (name === "view.set") {
      if (!(first instanceof ListValue) && !(first instanceof View && !first.dataView)) throw new Opaque(node, "TypedArray.set needs an ordinary list or typed view.")
      if (first instanceof View && first.buffer.detached) {
        this.transfer.use(first.buffer, "TypedArray.set source", node)
        throw detachedError()
      }
      const offset = nativeSize(args[1] ?? undef, node)
      const length = first instanceof ListValue ? first.elements.length : first.length
      if (offset + length > owner.length) throw new ScriptThrow(undefined, "RangeError", "Source values exceed target view.")
      const values: Value[] = []
      if (first instanceof ListValue) values.push(...first.elements)
      else
        for (let index = 0; index < length; index += 1) {
          const value = yield* this.get(first, String(index), node)
          if (value === unhandled) throw new Error("A typed view must handle integer indices.")
          values.push(value)
        }
      for (const [index, item] of values.entries()) yield* this.set(owner, String(index + offset), item, node)
      return undef
    }
    const start = sliceIndex(args[1] ?? undef, owner.length, node)
    const end = sliceIndex(args[2] ?? undef, owner.length, node, owner.length)
    for (let index = start; index < end; index += 1) yield* this.set(owner, String(index), first, node)
    return owner
  }

  private async *dataView(view: View, method: string, args: readonly Value[], node: Node): Run {
    const offset = nativeSize(args[0] ?? undef, node)
    const size = dataViewMethods.get(method)!
    if (offset + size > view.length) throw new ScriptThrow(undefined, "RangeError", "DataView access exceeds the view.")
    const write = method.startsWith("set")
    const little = truth(args[write ? 2 : 1] ?? undef, node)
    if (view.buffer.block.shared) yield { kind: "pause" }
    const get = Reflect.get(view.bytes, method) as ((...args: (number | bigint | boolean | undefined)[]) => unknown) | undefined
    if (get === undefined) throw new Opaque(node, `Native DataView operation ${method} is unavailable.`)
    try {
      if (write) {
        const value = args[1] ?? undef
        const atom = isScalar(value) ? value.raw : NaN
        if (!isScalar(value)) throw new Opaque(node, "DataView write needs a primitive value.")
        const numeric = method.includes("Big") ? atom : typeof atom === "bigint" ? atom : Number(atom)
        Reflect.apply(get, view.bytes, [offset, numeric, little])
        this.event(view, node, view.offset + offset, size, "Write", "Unordered")
        return undef
      }
      const numeric = Reflect.apply(get, view.bytes, [offset, little]) as Element
      this.event(view, node, view.offset + offset, size, "Read", "Unordered", numeric)
      return scalar(numeric, [], view.buffer.block.shared && view.buffer.block.agents.size > 1)
    } catch (error) {
      if (!(error instanceof TypeError || error instanceof RangeError || error instanceof SyntaxError)) throw error
      throw new ScriptThrow(undefined, error.name, error.message)
    }
  }
}

const memoryTerm = (event: MemoryEvent): string => {
  const clocks = [...event.clock].sort(([a], [b]) => a - b)
  const tick = event.clock.get(event.agent)!
  return `MemoryEvent(${event.id}, ${event.agent}, ${tick}, ${event.block}, ${event.start}, ${event.size}, ${event.mode}, ${event.order}, ${event.noTear}, map[${clocks.map(([agent, time]) => `${agent} := ${time}`).join(", ")}], [${event.readsFrom.join(", ")}])`
}

const eventWitness = (event: MemoryEvent): Readonly<Record<string, unknown>> => ({ ...event, clock: Object.fromEntries(event.clock) })

export const raceProjections = (events: readonly MemoryEvent[]): Projection[] => {
  const result: Projection[] = []
  for (const event of events) {
    const peers = events.filter((candidate) => candidate.id !== event.id)
    // Keep a concrete conflicting pair available for receipt bisection.
    for (const other of peers.length === 0 ? [event] : peers) {
      result.push({
        rule: RACE,
        site: event.site,
        property: "This shared-memory access has no unordered non-atomic overlap with another agent's write.",
        violation: "Two agents can reach conflicting shared-memory operations without a happens-before edge.",
        formula: `RaceFree(${memoryTerm(event)}, ${seq([memoryTerm(other)])})`,
        witness: { access: eventWitness(event), peer: eventWitness(other) },
      })
    }
  }
  return result
}
