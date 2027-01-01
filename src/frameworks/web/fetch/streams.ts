import { errorObject, runtimeThrow } from "./errors"
import { statusJsonPrefix } from "./status"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { BrowserPromise, JavaScriptThrow, RecordValue, type Value } from "../nav/values"
import { BODY, LOCK, STATUS, term, seq, type Member } from "./model"
import type { FetchHost } from "./host"
import { nativeHistory, replayBody } from "./stream-replay"

import {
  BlobValue,
  BodyValue,
  ByteValue,
  ReaderValue,
  StreamController,
  StreamIterator,
  StreamValue,
  collectBytes,
  record,
  rejected,
  typeError,
  type Action,
  type BodyMethod,
} from "./stream-values"
export { BlobValue, BodyValue, ByteValue, ReaderValue, StreamController, StreamIterator, StreamValue, collectBytes } from "./stream-values"
export type { Action, BodyMethod, Filter } from "./stream-values"

const actionTerm = (action: Action): string =>
  "reader" in action ? term(action.op, action.reader, action.stream) : term(action.op === "Consume" ? "BodyConsume" : action.op, action.stream)

export class Streams {
  readonly readers: ReaderValue[] = []
  readonly sources = new Map<number, StreamValue>()
  constructor(readonly host: FetchHost) {}

  async makeClosed(chunks: readonly Value[], sourceId?: number): Promise<StreamValue> {
    const stream = new StreamValue(this.host.id(), undefined, 0, new StreamController(false), true)
    this.sources.set(stream.id, stream)
    for (const value of chunks) await this.enqueue(stream, value, undefined, sourceId)
    this.close(stream)
    return stream
  }

  async makeBody(body: Value, site: Node): Promise<StreamValue | null> {
    if (body == null) return null
    if (body instanceof StreamValue) return body
    if (body instanceof ByteValue) return await this.makeClosed([new ByteValue(body.bytes.slice())])
    if (body instanceof BlobValue) return await this.makeClosed([new ByteValue(body.bytes)])
    if (typeof body === "string") return await this.makeClosed([new ByteValue(new globalThis.TextEncoder().encode(body))])
    throw new Boundary("This BodyInit conversion is outside the supported Fetch projection.", site)
  }

  async create(source: Value, strategy: Value, site: Node): Promise<StreamValue> {
    const { host } = this
    const type = await host.field(source, "type", site)
    if (type !== undefined && type !== "bytes") throw new Boundary("The ReadableStream source type could not be projected.", site)
    const byteStream = type === "bytes"
    const highWaterMark = (await host.field(strategy, "highWaterMark", site)) ?? (byteStream ? 0 : 1)
    if (typeof highWaterMark !== "number" || !Number.isFinite(highWaterMark) || highWaterMark < 0 || (await host.field(strategy, "size", site)) !== undefined)
      throw new Boundary("The stream queuing strategy is outside the supported size and range.", site)
    const stream = new StreamValue(host.id(), source, highWaterMark, new StreamController(byteStream), false)
    this.sources.set(stream.id, stream)
    const start = await host.field(source, "start", site)
    stream.starting = true
    const startup = host.schedule.fulfilled(start === undefined ? undefined : await host.vm.invoke(start, [stream.controller], site, source))
    host.schedule.wait(startup, "readable stream start", async () => {
      stream.starting = false
      if (startup.state === "rejected") this.fail(stream, startup.value)
      else await this.pump(stream, site)
    })
    return stream
  }

  read(receiver: Value, key: string): Member {
    const m = this.host.method
    if (receiver instanceof BodyValue) return this.bodyMember(receiver, key)
    if (receiver instanceof StreamValue) {
      if (key === "locked") return { value: receiver.reader !== undefined }
      if (key === "getReader") return { value: m(receiver, key, async ([options], node) => await this.acquire(receiver, options, node)) }
      if (key === "cancel") return { value: m(receiver, key, async ([reason], node) => await this.cancel(receiver, null, reason, node)) }
      if (key === "values")
        return {
          value: m(receiver, key, async ([options], node) => await this.iterator(receiver, this.host.vm.truth(await this.host.field(options, "preventCancel", node), node), node)),
        }
    }
    if (receiver instanceof StreamIterator) {
      if (key === "next") return { value: m(receiver, key, async (_args, node) => await this.iteratorNext(receiver, node)) }
      if (key === "return") return { value: m(receiver, key, async ([value], node) => await this.iteratorReturn(receiver, value, node)) }
    }
    if (receiver instanceof ReaderValue) {
      if (key === "closed") return { value: receiver.closedResult }
      if (key === "read")
        return {
          value: m(receiver, key, async (_args, node) => {
            if (receiver.mode === "byob") throw new Boundary("BYOB read buffer filling is outside this projection.", node)
            return await this.next(receiver.stream, receiver, node)
          }),
        }
      if (key === "cancel") return { value: m(receiver, key, async ([reason], node) => await this.cancel(receiver.stream, receiver, reason, node)) }
      if (key === "releaseLock") return { value: m(receiver, key, async () => this.release(receiver)) }
    }
    if (receiver instanceof StreamController) {
      if (key === "enqueue") return { value: m(receiver, key, async ([chunk], node) => await this.enqueue(receiver.stream, chunk, node)) }
      if (key === "close") return { value: m(receiver, key, async () => this.close(receiver.stream)) }
      if (key === "error") return { value: m(receiver, key, async ([reason]) => this.fail(receiver.stream, reason)) }
      if (key === "desiredSize") return { value: receiver.stream.failed ? null : receiver.stream.closed ? 0 : receiver.stream.highWaterMark - receiver.stream.chunks.length }
    }
    return undefined
  }

  private bodyMember(body: BodyValue, key: string): Member {
    const { host } = this
    switch (key) {
      case "body":
        return { value: body.stream }
      case "bodyUsed":
        return { value: body.stream?.touched ?? false }
      case "ok":
        return { value: body.status >= 200 && body.status <= 299 }
      case "status":
        return { value: body.status }
      case "statusText":
        return { value: body.statusText }
      case "url":
        return { value: body.url }
      case "redirected":
        return { value: body.redirected }
      case "headers":
        return { value: body.headers }
      case "signal":
        if (body.role === "Request") return { value: body.signal }
        return undefined
      case "type":
        if (body.role === "Response") return { value: body.filter === "OpaqueRedirect" ? "opaqueredirect" : body.filter === "ErrorResponse" ? "error" : body.filter.toLowerCase() }
        return undefined
      case "json":
      case "text":
      case "blob":
      case "arrayBuffer":
      case "bytes":
      case "clone":
        return { value: host.method(body, key, async (_args, node) => await this.bodyUse(body, key, node)) }
      default:
        return undefined
    }
  }

  private async bodyUse(body: BodyValue, method: BodyMethod, site: Node): Promise<Value> {
    const stream = body.stream
    const locked = stream?.reader !== undefined
    const owner = stream?.reader instanceof ReaderValue ? stream.reader.id : locked ? -1 : 0
    const disturbed = stream?.touched ?? false
    const history = [...(stream?.actions ?? [])]
    const chunks = stream?.sourceChunks
    const replayInput = chunks?.every((value) => value instanceof ByteValue) ? collectBytes(chunks.map((value) => (value as ByteValue).bytes)) : undefined
    this.host.emit({
      rule: BODY,
      node: site,
      property: "Every reached Fetch body operation has a usable body.",
      proposition: term("BodyAvailableAt", term("Body", stream?.id ?? 0, stream !== null), method === "clone" ? "Clone" : "Consume", seq(history.map(actionTerm))),
      violation: "The same Fetch body is disturbed or locked when this operation attempts to use it.",
      evidence: { object: body.id, stream: stream?.id ?? null, role: body.role, method, lockedBy: owner, disturbed, history },
      replay: async () => await replayBody(history, method, body.role, replayInput),
    })
    if (locked || disturbed) {
      if (method === "clone") throw typeError()
      return rejected(this.host, errorObject("TypeError"))
    }
    if (method === "clone") {
      if (stream !== null) {
        if (!stream.closing || stream.failed) throw new Boundary("Cloning a live producer requires modeling tee and backpressure.", site)
        stream.reader = "internal"
        stream.actions.push({ op: "InternalLock", stream: stream.id })
        body.stream = await this.makeClosed(stream.chunks)
      }
      return await this.host.network.clone(body, stream === null ? null : await this.makeClosed(stream.chunks), site)
    }
    if (body.role === "Response") this.reportStatus(body, method, site)
    const { schedule } = this.host
    const result = new BrowserPromise()
    const convert = (bytes: Uint8Array): void => {
      try {
        schedule.settle(result, this.convert(body, method, bytes, site))
      } catch (error) {
        if (!(error instanceof JavaScriptThrow)) throw error
        schedule.settle(result, error.value, true)
      }
    }
    if (stream === null) {
      convert(new Uint8Array())
      return result
    }
    stream.actions.push({ op: "Consume", stream: stream.id, method })
    stream.touched = true
    stream.reader = "internal"
    const pieces: Uint8Array[] = []
    const finish = (job: () => Promise<unknown>): void => {
      schedule.task("fetch", 0, "complete Fetch body consumption", job)
    }
    const consume = async (): Promise<void> => {
      const next = await this.next(stream, null, site)
      schedule.wait(next, "consume body stream", async () => {
        if (next.state === "rejected") finish(async () => schedule.settle(result, next.value, true))
        else if (next.value instanceof RecordValue && next.value.fields.get("done") === true) finish(async () => convert(collectBytes(pieces)))
        else {
          const chunk = next.value instanceof RecordValue ? next.value.fields.get("value") : undefined
          if (chunk instanceof ByteValue) {
            pieces.push(chunk.bytes.slice())
            await consume()
          } else finish(async () => schedule.settle(result, errorObject("TypeError"), true))
        }
      })
    }
    await consume()
    return result
  }

  reportStatus(body: BodyValue, suffix: BodyMethod | "getReader", site: Node): void {
    if (this.host.network.uncertain.has(body) && (suffix === "json" || suffix === "getReader")) {
      this.host.issue(STATUS, site, "The response status and bytes are not known. Supply a response route to verify this body operation.")
      return
    }
    const operation = suffix === "json" ? "JSONBody" : suffix === "getReader" ? "ReaderBody" : suffix === "text" ? "TextBody" : "BytesBody"
    const hasStream = body.stream !== null
    this.host.emit({
      rule: STATUS,
      node: site,
      property: "This response operation requires a body only on paths where the filtered response exposes one.",
      proposition: term("StatusAllows", body.filter, body.status, hasStream, operation),
      violation:
        operation === "JSONBody"
          ? "This HTTP response exposes no body. Its JSON read parses empty input and rejects."
          : "This HTTP response exposes no stream for the attempted reader acquisition.",
      evidence: { response: body.id, filter: body.filter, status: body.status, hasStream, operation: suffix, url: body.url },
      replay: async () => {
        const native = new globalThis.Response(null, { status: 204 })
        try {
          if (suffix === "json") await native.json()
          else native.body!.getReader()
        } catch (error) {
          return { body: native.body, mechanism: "filtered null-body projection", error: error instanceof Error ? error.name : String(error) }
        }
        return undefined
      },
    })
  }

  reportStatusComparison(body: BodyValue, wanted: number, site: Node): void {
    this.host.emit({
      rule: STATUS,
      node: site,
      property: "The response exposes an HTTP status value for this comparison.",
      proposition: term("StatusExposesHttpCode", body.filter, body.status, wanted),
      violation: "This response hides the HTTP status. Its exposed status is zero and cannot match the compared HTTP code.",
      evidence: { response: body.id, filter: body.filter, actual: body.status, wanted },
      replay: async () => {
        const projection = globalThis.Response.error()
        return projection.status === 0 && projection.status !== wanted
          ? { mechanism: "native status-zero projection", exposedStatus: projection.status, wanted, matches: false }
          : undefined
      },
    })
  }

  private convert(body: BodyValue, method: Exclude<BodyMethod, "clone">, bytes: Uint8Array, site: Node): Value {
    const { host } = this
    if (method === "arrayBuffer" || method === "bytes") return new ByteValue(bytes, undefined, method === "arrayBuffer")
    if (method === "blob") return new BlobValue(bytes, String(host.header(body.headers, "content-type") ?? ""))
    const text = new globalThis.TextDecoder().decode(bytes)
    if (method === "text") return text
    statusJsonPrefix(host, body, bytes, text, site)
    try {
      return host.payload(host.fromJSON(JSON.parse(text), site), body.signal)
    } catch (error) {
      if (error instanceof SyntaxError) throw runtimeThrow("SyntaxError")
      throw error
    }
  }

  private async acquire(stream: StreamValue, options: Value, site: Node): Promise<ReaderValue> {
    if (stream.reader !== undefined) throw typeError()
    const mode = await this.host.field(options, "mode", site)
    if (mode !== undefined && mode !== "byob") throw typeError()
    if (mode === "byob" && !stream.controller.byteStream) throw typeError()
    const reader = new ReaderValue(stream, this.host.id(), site, mode ?? "default")
    stream.reader = reader
    stream.actions.push({ op: "Acquire", reader: reader.id, stream: stream.id })
    this.readers.push(reader)
    if (stream.closed || stream.failed) this.host.schedule.settle(reader.closedResult, stream.error, stream.failed)
    return reader
  }

  private release(reader: ReaderValue): undefined {
    const { stream } = reader
    if (stream.reader !== reader) return undefined
    stream.reader = undefined
    stream.actions.push({ op: "Release", reader: reader.id, stream: stream.id })
    this.host.schedule.settle(reader.closedResult, errorObject("TypeError"), true)
    for (const read of stream.reads.splice(0)) this.host.schedule.settle(read.promise, errorObject("TypeError"), true)
    return undefined
  }

  private async next(stream: StreamValue, reader: ReaderValue | null, site: Node): Promise<BrowserPromise> {
    const { schedule } = this.host
    if (reader !== null && stream.reader !== reader) return rejected(this.host, errorObject("TypeError"))
    if (reader !== null) stream.actions.push({ op: "Read", reader: reader.id, stream: stream.id })
    stream.touched = true
    if (stream.failed) return rejected(this.host, stream.error)
    if (stream.closed) return schedule.fulfilled(record(true))
    if (stream.chunks.length > 0) {
      const value = stream.chunks.shift()
      if (stream.closing && stream.chunks.length === 0) this.end(stream)
      else await this.pump(stream, site)
      return schedule.fulfilled(record(false, value))
    }
    const promise = new BrowserPromise()
    stream.reads.push({ promise, reader })
    await this.pump(stream, site)
    return promise
  }

  private async enqueue(stream: StreamValue, input: Value, site?: Node, sourceId = stream.id): Promise<undefined> {
    if (stream.closed || stream.closing || stream.failed) throw typeError()
    let value = input instanceof ByteValue && !input.bufferOnly ? new ByteValue(input.bytes, sourceId) : input
    if (stream.controller.byteStream) {
      if (!(value instanceof ByteValue) || value.bufferOnly || value.bytes.byteLength === 0 || !(value.bytes.buffer instanceof ArrayBuffer)) throw typeError()
      const { byteLength, byteOffset, buffer } = value.bytes
      const moved = globalThis.structuredClone(buffer, { transfer: [buffer] })
      value = new ByteValue(new Uint8Array(moved, byteOffset, byteLength), sourceId)
    }
    stream.sourceChunks.push(value)
    const demand = stream.reads.shift()
    if (demand !== undefined) this.host.schedule.settle(demand.promise, record(false, value))
    else stream.chunks.push(value)
    if (site !== undefined) await this.pump(stream, site)
    return undefined
  }

  private close(stream: StreamValue): undefined {
    if (stream.closed || stream.closing || stream.failed) throw typeError()
    stream.closing = true
    if (stream.chunks.length === 0) this.end(stream)
    return undefined
  }

  private end(stream: StreamValue): void {
    stream.closed = true
    if (stream.reader instanceof ReaderValue) this.host.schedule.settle(stream.reader.closedResult, undefined)
    for (const read of stream.reads.splice(0)) this.host.schedule.settle(read.promise, record(true))
  }

  fail(stream: StreamValue, reason: Value): undefined {
    if (stream.closed || stream.failed) return undefined
    stream.failed = true
    stream.error = reason
    stream.chunks.length = 0
    if (stream.reader instanceof ReaderValue) this.host.schedule.settle(stream.reader.closedResult, reason, true)
    for (const read of stream.reads.splice(0)) this.host.schedule.settle(read.promise, reason, true)
    return undefined
  }

  private async pump(stream: StreamValue, site: Node): Promise<void> {
    if (stream.starting || stream.closed || stream.closing || stream.failed || (stream.reads.length === 0 && stream.highWaterMark <= stream.chunks.length)) return
    if (stream.pulling) {
      stream.pullAgain = true
      return
    }
    const pull = await this.host.field(stream.source, "pull", site)
    if (pull === undefined) return
    stream.pulling = true
    let result: BrowserPromise
    try {
      result = this.host.schedule.fulfilled(await this.host.vm.invoke(pull, [stream.controller], site, stream.source))
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      this.fail(stream, error.value)
      return
    }
    this.host.schedule.wait(result, "readable stream pull", async () => {
      stream.pulling = false
      if (result.state === "rejected") this.fail(stream, result.value)
      else if (stream.pullAgain) {
        stream.pullAgain = false
        await this.pump(stream, site)
      }
    })
  }

  private async cancel(stream: StreamValue, reader: ReaderValue | null, reason: Value, site: Node): Promise<BrowserPromise> {
    const { host } = this
    if (reader === null ? stream.reader !== undefined : stream.reader !== reader) return rejected(host, errorObject("TypeError"))
    if (reader !== null) stream.actions.push({ op: "Cancel", reader: reader.id, stream: stream.id })
    else stream.actions.push({ op: "DirectCancel", stream: stream.id })
    stream.touched = true
    if (stream.closed) return host.schedule.fulfilled(undefined)
    if (stream.failed) return rejected(host, stream.error)
    stream.cancelled = true
    stream.chunks.length = 0
    this.end(stream)
    const cancel = await host.field(stream.source, "cancel", site)
    if (cancel === undefined) return host.schedule.fulfilled(undefined)
    try {
      const before = host.schedule.fulfilled(await host.vm.invoke(cancel, [reason], site, stream.source))
      const result = new BrowserPromise()
      host.schedule.wait(before, "cancel readable stream", async () =>
        host.schedule.settle(result, before.state === "rejected" ? before.value : undefined, before.state === "rejected")
      )
      return result
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      return rejected(host, error.value)
    }
  }

  async iterator(stream: StreamValue, preventCancel: boolean, site: Node): Promise<StreamIterator> {
    return new StreamIterator(await this.acquire(stream, undefined, site), preventCancel)
  }

  async iteratorNext(iterator: StreamIterator, site: Node): Promise<BrowserPromise> {
    const { schedule } = this.host
    if (iterator.done) return schedule.fulfilled(record(true))
    if (iterator.running) throw new Boundary("Two simultaneous stream iterator calls require serialized iterator requests.", site)
    const { reader } = iterator
    const next = await this.next(reader.stream, reader, site)
    const result = new BrowserPromise()
    iterator.running = true
    schedule.wait(next, "stream iterator next", async () => {
      iterator.running = false
      if (next.state === "rejected" || (next.value instanceof RecordValue && next.value.fields.get("done") === true)) {
        iterator.done = true
        this.release(reader)
      }
      schedule.settle(result, next.value, next.state === "rejected")
    })
    return result
  }

  async iteratorReturn(iterator: StreamIterator, value: Value, site: Node): Promise<BrowserPromise> {
    const { schedule } = this.host
    if (iterator.done) return schedule.fulfilled(record(true, value))
    if (iterator.running) throw new Boundary("Closing a stream iterator with a pending next request needs iterator queue lowering.", site)
    iterator.done = true
    const { reader } = iterator
    const cancellation = iterator.preventCancel ? schedule.fulfilled(undefined) : await this.cancel(reader.stream, reader, value, site)
    this.release(reader)
    const result = new BrowserPromise()
    schedule.wait(cancellation, "stream iterator return", async () => {
      schedule.settle(result, cancellation.state === "rejected" ? cancellation.value : record(true, value), cancellation.state === "rejected")
    })
    return result
  }

  finish(owned: ReadonlySet<Value>): void {
    for (const reader of this.readers) {
      const { stream, id, site } = reader
      const escaped = owned.has(reader)
      const history = stream.actions.slice()
      this.host.emit({
        rule: LOCK,
        node: site,
        property: "On each reached completion the acquired reader releases its lock or transfers its ownership.",
        proposition: term("ReaderReleased", stream.id, id, escaped, seq(history.map(actionTerm))),
        violation: "This completion leaves its stream locked by the acquired reader. Cancelling a stream does not release its reader lock.",
        evidence: { stream: stream.id, reader: id, escaped, history },
        replay: async () => {
          const { readers, body: native } = await nativeHistory(history, "Response")
          try {
            return !escaped && native.body?.locked && readers.has(id) ? { locked: native.body.locked, reader: id, history } : undefined
          } finally {
            for (const alive of readers.values()) alive.releaseLock()
          }
        },
      })
    }
  }
}
