import { runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { BrowserPromise, JavaScriptThrow, RecordValue, type Value } from "../nav/values"
import type { FetchHost } from "./host"

export type BodyMethod = "json" | "text" | "arrayBuffer" | "bytes" | "blob" | "clone"
export type Filter = "Default" | "ErrorResponse" | "Basic" | "Cors" | "Opaque" | "OpaqueRedirect"
export type Action =
  | { readonly op: "Acquire" | "Release" | "Cancel" | "Read"; readonly reader: number; readonly stream: number }
  | { readonly op: "Consume"; readonly stream: number; readonly method: BodyMethod }
  | { readonly op: "InternalLock" | "Transfer" | "DirectCancel"; readonly stream: number }

export class ByteValue extends RecordValue {
  constructor(
    readonly bytes: Uint8Array,
    readonly source?: number,
    readonly bufferOnly = false
  ) {
    super(bufferOnly ? "ArrayBuffer" : "Uint8Array")
  }
}

export class BlobValue extends RecordValue {
  constructor(
    readonly bytes: Uint8Array,
    readonly mediaType = ""
  ) {
    super("Blob")
  }
}

interface ReadRequest {
  readonly promise: BrowserPromise
  readonly reader: ReaderValue | null
}

export class StreamValue extends RecordValue {
  readonly chunks: Value[] = []
  readonly sourceChunks: Value[] = []
  readonly reads: ReadRequest[] = []
  readonly actions: Action[] = []
  reader: ReaderValue | "internal" | undefined
  touched = false
  closing = false
  closed = false
  cancelled = false
  failed = false
  error: Value
  starting = false
  pulling = false
  pullAgain = false

  constructor(
    readonly id: number,
    readonly source: Value,
    readonly highWaterMark: number,
    readonly controller: StreamController,
    readonly predetermined: boolean
  ) {
    super("ReadableStream")
    controller.stream = this
  }
}

export class StreamController extends RecordValue {
  stream!: StreamValue
  constructor(readonly byteStream: boolean) {
    super("ReadableStreamController")
  }
}

export class ReaderValue extends RecordValue {
  readonly closedResult = new BrowserPromise()
  constructor(
    readonly stream: StreamValue,
    readonly id: number,
    readonly site: Node,
    readonly mode: "default" | "byob" = "default"
  ) {
    super("ReadableStreamDefaultReader")
  }
}

export class StreamIterator extends RecordValue {
  done = false
  running = false
  constructor(
    readonly reader: ReaderValue,
    readonly preventCancel: boolean
  ) {
    super("ReadableStreamIterator")
  }
}

export class BodyValue extends RecordValue {
  constructor(
    readonly id: number,
    readonly role: "Response" | "Request",
    public stream: StreamValue | null,
    readonly status: number,
    readonly filter: Filter,
    readonly url: string,
    readonly headers: Value,
    readonly redirected: boolean,
    readonly signal?: import("./abort").SignalValue,
    readonly statusText = ""
  ) {
    super(role)
  }
}

export const typeError = (): JavaScriptThrow => runtimeThrow("TypeError")
export const rejected = (host: FetchHost, value: Value): BrowserPromise => {
  const promise = new BrowserPromise()
  host.schedule.settle(promise, value, true)
  return promise
}

export const record = (done: boolean, value: Value = undefined): RecordValue => {
  const item = new RecordValue()
  item.fields.set("done", done)
  item.fields.set("value", value)
  return item
}

export const collectBytes = (pieces: readonly Uint8Array[]): Uint8Array<ArrayBuffer> => {
  const output = new Uint8Array(pieces.reduce((size, item) => size + item.byteLength, 0))
  let cursor = 0
  for (const piece of pieces) {
    output.set(piece, cursor)
    cursor += piece.byteLength
  }
  return output
}
