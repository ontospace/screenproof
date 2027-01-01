import { runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { RecordValue, type Value } from "../nav/values"
import { BlobValue, ByteValue } from "./streams"
import type { FetchHost } from "./host"
import type { Member } from "./model"

export const createBlob = async (host: FetchHost, parts: Value, options: Value, site: Node): Promise<BlobValue> => {
  if (parts !== undefined && !Array.isArray(parts)) throw new Boundary("Blob parts must be a finite array.", site)
  const chunks = (parts ?? []).map((part) => (part instanceof ByteValue || part instanceof BlobValue ? part.bytes : new globalThis.TextEncoder().encode(host.string(part, site))))
  const bytes = new Uint8Array(chunks.reduce((size, data) => size + data.length, 0))
  let offset = 0
  for (const chunk of chunks) {
    bytes.set(chunk, offset)
    offset += chunk.length
  }
  return new BlobValue(bytes, host.string((await host.field(options, "type", site)) ?? "", site).toLowerCase())
}

export const byteArray = (host: FetchHost, input: Value, offset: Value, length: Value, site: Node): ByteValue => {
  if (Array.isArray(input)) return new ByteValue(Uint8Array.from(input, (value) => host.number(value, site)))
  if (input instanceof ByteValue) {
    if (!input.bufferOnly) return new ByteValue(input.bytes.slice(), input.source)
    try {
      const start = offset === undefined ? 0 : host.number(offset, site)
      const size = length === undefined ? undefined : host.number(length, site)
      return new ByteValue(new Uint8Array(input.bytes.buffer, input.bytes.byteOffset + start, size), input.source)
    } catch (error) {
      if (error instanceof RangeError) throw runtimeThrow("RangeError")
      throw error
    }
  }
  const size = input === undefined ? 0 : host.number(input, site)
  if (!Number.isSafeInteger(size) || size < 0 || size > 65536) throw new Boundary("The typed-array size exceeds the finite byte domain.", site)
  return new ByteValue(new Uint8Array(size))
}

export const binaryMember = (host: FetchHost, receiver: Value, key: string, site: Node): Member => {
  if (receiver instanceof RecordValue && receiver.type === "TextEncoder") {
    if (key === "encoding") return { value: "utf-8" }
    if (key === "encode") return { value: host.method(receiver, key, async ([value], node) => new ByteValue(new globalThis.TextEncoder().encode(host.string(value ?? "", node)))) }
  }
  if (receiver instanceof BlobValue) {
    if (key === "size") return { value: receiver.bytes.length }
    if (key === "type") return { value: receiver.mediaType }
    if (key === "text") return { value: host.method(receiver, key, async () => host.schedule.fulfilled(new globalThis.TextDecoder().decode(receiver.bytes))) }
    if (key === "arrayBuffer") return { value: host.method(receiver, key, async () => host.schedule.fulfilled(new ByteValue(receiver.bytes.slice(), undefined, true))) }
  }
  if (!(receiver instanceof ByteValue)) return undefined
  if (key === "byteLength" || (!receiver.bufferOnly && key === "length")) return { value: receiver.bytes.length }
  if (!receiver.bufferOnly && key === "byteOffset") return { value: receiver.bytes.byteOffset }
  if (!receiver.bufferOnly && key === "buffer") {
    const buffer = receiver.bytes.buffer
    const prior = host.byteBuffers.get(buffer)
    if (prior !== undefined) return { value: prior }
    const wrapped = new ByteValue(new Uint8Array(buffer), receiver.source, true)
    host.byteBuffers.set(buffer, wrapped)
    return { value: wrapped }
  }
  if (key === "slice" || (!receiver.bufferOnly && key === "subarray"))
    return {
      value: host.method(receiver, key, async ([start, end], node) => {
        const from = start === undefined ? 0 : host.number(start, node)
        const to = end === undefined ? undefined : host.number(end, node)
        const result = key === "slice" ? receiver.bytes.slice(from, to) : receiver.bytes.subarray(from, to)
        return new ByteValue(result, receiver.source, receiver.bufferOnly)
      }),
    }
  if (!receiver.bufferOnly && String(Number(key)) === key) return { value: receiver.bytes[Number(key)] }
  throw new Boundary(`Byte buffer member '${key}' needs more lowering.`, site)
}
