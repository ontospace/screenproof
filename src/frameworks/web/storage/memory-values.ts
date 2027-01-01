import type { Node } from "../../../lang/ts"
import { Opaque, type Site } from "./model"
import type { Clock } from "./scheduler"
import { ListValue, RecordValue, ScriptThrow, isScalar, primitive, raw, scalar, undef, type Value } from "./values"

export type Mode = "Read" | "Write" | "Rmw"
export type Order = "SeqCst" | "Unordered"
export type Element = number | bigint

export interface MemoryEvent {
  readonly id: number
  readonly site: Site
  readonly agent: number
  readonly block: number
  readonly start: number
  readonly size: number
  readonly mode: Mode
  readonly order: Order
  readonly noTear: boolean
  readonly clock: Clock
  readonly readsFrom: readonly number[]
  readonly value?: string
}

export class Block {
  readonly bytes: ArrayBuffer
  readonly producers: (MemoryEvent | undefined)[]
  readonly agents = new Set<number>()

  constructor(
    readonly id: number,
    readonly size: number,
    readonly shared: boolean
  ) {
    this.bytes = new ArrayBuffer(size)
    this.producers = Array.from({ length: size })
  }
}

export class BufferValue extends RecordValue {
  detached = false

  constructor(
    readonly block: Block,
    id: number
  ) {
    super(block.shared ? "SharedArrayBuffer" : "ArrayBuffer", id)
  }
}

export class CanvasValue extends RecordValue {
  detached = false
  context?: string

  constructor(
    public width: number,
    public height: number,
    id: number
  ) {
    super("OffscreenCanvas", id)
  }
}

type Typed = Int8Array | Uint8Array | Uint8ClampedArray | Int16Array | Uint16Array | Int32Array | Uint32Array | Float32Array | Float64Array | BigInt64Array | BigUint64Array
interface TypedCtor {
  readonly BYTES_PER_ELEMENT: number
  new (buffer: ArrayBuffer, start: number, count: number): Typed
}

const typed = new Map<string, TypedCtor>(
  Object.entries({
    Int8Array,
    Uint8Array,
    Uint8ClampedArray,
    Int16Array,
    Uint16Array,
    Int32Array,
    Uint32Array,
    Float32Array,
    Float64Array,
    BigInt64Array,
    BigUint64Array,
  })
)
const float16 = Reflect.get(globalThis, "Float16Array") as TypedCtor | undefined
if (float16 !== undefined) typed.set("Float16Array", float16)

export const constructors = new Set([...typed.keys(), "DataView", "ArrayBuffer", "SharedArrayBuffer", "OffscreenCanvas"])

export class View extends RecordValue {
  readonly bytes: DataView | Typed
  readonly width: number
  readonly atomic: boolean
  readonly waitable: boolean
  readonly noTear: boolean

  constructor(
    readonly buffer: BufferValue,
    type: string,
    readonly offset: number,
    readonly length: number,
    id: number
  ) {
    super(type, id)
    const Ctor = typed.get(type)
    this.width = Ctor?.BYTES_PER_ELEMENT ?? 1
    this.bytes = Ctor === undefined ? new DataView(buffer.block.bytes, offset, length) : new Ctor(buffer.block.bytes, offset, length)
    this.noTear = Ctor !== undefined && !type.startsWith("Float") && !type.startsWith("Big") && type !== "Uint8ClampedArray"
    this.atomic = this.noTear || type === "BigInt64Array" || type === "BigUint64Array"
    this.waitable = type === "Int32Array" || type === "BigInt64Array"
  }

  get dataView(): boolean {
    return this.bytes instanceof DataView
  }

  element(index: number): Element {
    return (this.bytes as Typed)[index]!
  }

  put(index: number, value: Element): void {
    Reflect.set(this.bytes, index, value)
  }

  address(index: number): number {
    return this.offset + index * this.width
  }
}

export const typedNumber = (target: View, value: Value, node: Node): Element => {
  const primitive = raw(value, node)
  if (target.type === "BigInt64Array" || target.type === "BigUint64Array") {
    if (typeof primitive === "number" || primitive == null) throw new ScriptThrow(undefined, "TypeError", "Cannot convert value to BigInt")
    try {
      return BigInt(primitive as bigint | boolean | string)
    } catch {
      throw new ScriptThrow(undefined, "SyntaxError", "Invalid BigInt")
    }
  }
  if (typeof primitive === "bigint") throw new ScriptThrow(undefined, "TypeError", "Cannot convert BigInt to number")
  return Number(primitive)
}

export const nativeSize = (v: Value, node: Node): number => {
  const input = primitive(v, node)
  if (input.weak) throw new Opaque(node, "A buffer length, byte offset or index depends on an unresolved weak-memory read.")
  const value = input.raw
  if (typeof value === "bigint") throw new ScriptThrow(undefined, "TypeError", "Cannot convert BigInt to number")
  const integer = Math.trunc(Number(value) || 0)
  if (!Number.isSafeInteger(integer) || integer < 0) throw new ScriptThrow(undefined, "RangeError", "Invalid index or length")
  if (integer > 4096) throw new Opaque(node, "A byte allocation or index exceeds the 4,096-byte projection bound.")
  return integer
}

export const sliceIndex = (v: Value, length: number, node: Node, fallback = 0): number => {
  if (isScalar(v) && v.raw === undefined) return fallback
  const input = primitive(v, node)
  if (input.weak) throw new Opaque(node, "A buffer length, byte offset or index depends on an unresolved weak-memory read.")
  const value = input.raw
  if (typeof value === "bigint") throw new ScriptThrow(undefined, "TypeError", "Cannot convert BigInt to number")
  const integer = Math.trunc(Number(value) || 0)
  return integer < 0 ? Math.max(length + integer, 0) : Math.min(integer, length)
}

export const isIndex = (index: number, length: number): boolean => Number.isInteger(index) && !Object.is(index, -0) && index >= 0 && index < length

export const detachedError = (canvas = false): ScriptThrow => new ScriptThrow(undefined, canvas ? "InvalidStateError" : "TypeError", "The sender object is detached")

export const viewWidth = (type: string): number | undefined => (type === "DataView" ? 1 : typed.get(type)?.BYTES_PER_ELEMENT)

export const viewCount = (value: Value, node: Node): number => {
  if (value instanceof View) return value.length
  if (value instanceof ListValue) return value.elements.length
  return nativeSize(value, node)
}

export const initialValues = (value: Value): readonly Value[] => {
  if (value instanceof ListValue) return value.elements
  if (value instanceof View && !value.dataView) return Array.from({ length: value.length }, (_, i) => (value.buffer.detached ? undef : scalar(value.element(i))))
  return []
}

export const dataViewMethods = new Map<string, number>(
  Object.entries({
    getInt8: 1,
    getUint8: 1,
    setInt8: 1,
    setUint8: 1,
    getInt16: 2,
    getUint16: 2,
    setInt16: 2,
    setUint16: 2,
    getFloat16: 2,
    setFloat16: 2,
    getInt32: 4,
    getUint32: 4,
    setInt32: 4,
    setUint32: 4,
    getFloat32: 4,
    setFloat32: 4,
    getFloat64: 8,
    setFloat64: 8,
    getBigInt64: 8,
    getBigUint64: 8,
    setBigInt64: 8,
    setBigUint64: 8,
  })
)
