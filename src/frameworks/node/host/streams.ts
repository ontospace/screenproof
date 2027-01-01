import { TextEncoder } from "node:util"
import type { Node } from "../../../lang/ts"
import { attach, emit, emitter, targetEmitter } from "./emitter"
import { RuntimeThrow, STREAM, callable, constructor, isRef, isText, seq, textOf, type Code, type EmitterState, type FlowOp, type Ref, type StreamState, type Value } from "./model"
import { describe } from "./runtime"
import { objectOption, type Vm } from "./vm"

const encoder = new TextEncoder()
export const newStream = (vm: Vm, transport: EmitterState["transport"], options: Value, node: Node, sourceItems?: readonly Value[], file?: string): Ref => {
  const r = vm.runtime
  const get = (name: string): Value => objectOption(vm, options, name, node)
  const objectMode = get("writableObjectMode") === true || get("objectMode") === true || (sourceItems !== undefined && get("objectMode") !== false)
  const readObjectMode = get("readableObjectMode") === true || get("objectMode") === true || (sourceItems !== undefined && get("objectMode") !== false)
  const waterMark = get("highWaterMark") ?? get("writableHighWaterMark") ?? (objectMode ? 16 : 65_536)
  const readHighWaterMark = get("highWaterMark") ?? get("readableHighWaterMark") ?? (readObjectMode ? 16 : 65_536)
  if (typeof waterMark !== "number" || !Number.isSafeInteger(waterMark) || waterMark < 0) throw new RuntimeThrow(r.error("Invalid stream highWaterMark"))
  if (typeof readHighWaterMark !== "number" || !Number.isSafeInteger(readHighWaterMark) || readHighWaterMark < 0)
    throw new RuntimeThrow(r.error("Invalid stream readableHighWaterMark"))
  if (get("construct") !== undefined || get("final") !== undefined || get("destroy") !== undefined)
    return r.unsupported(node, "The stream has a custom construction, finalization, or destruction hook.")
  const state: StreamState = {
    highWaterMark: waterMark,
    objectMode,
    decodeStrings: get("decodeStrings") !== false,
    readHighWaterMark,
    readObjectMode,
    write: get(transport === "Transform" ? "transform" : "write"),
    writev: get("writev"),
    read: get("read"),
    operations: [],
    waiting: [],
    ...(file === undefined ? {} : { file }),
    readQueue: [],
    ...(sourceItems === undefined ? {} : { sourceItems }),
    readIndex: 0,
    readRequested: false,
    readDone: false,
    endEmitted: false,
    readLength: 0,
    ready: transport !== "WriteStream",
    buffered: 0,
    pressured: false,
    writing: false,
    flushing: false,
    ending: false,
    flowing: false,
    flowBlocked: false,
  }
  return emitter(r, transport, state)
}

const stateOf = (vm: Vm, ref: Ref, node: Node): StreamState => {
  const state = vm.runtime.object(ref).stream
  return state ?? vm.runtime.unsupported(node, "The stream receiver has no modeled writable or readable state.")
}

const encode = (op: FlowOp): string => ("bytes" in op ? constructor(op.kind, op.bytes) : op.kind)

export const buffer = (vm: Vm, size: number, content = ""): Ref => {
  const ref = vm.runtime.alloc("buffer", { byteLength: size })
  vm.runtime.object(ref).fields.set("text", content)
  return ref
}

const chunkInfo = (vm: Vm, state: StreamState, value: Value, encoding: Value, node: Node): { size: number; chunk: Value; encoding: Value } => {
  const r = vm.runtime
  if (value === null) throw new RuntimeThrow(r.error("May not write null values to stream", "ERR_STREAM_NULL_VALUES"))
  if (state.objectMode) return { size: 1, chunk: value, encoding: encoding ?? "utf8" }
  const text = textOf(value)
  if (text !== undefined) {
    if (encoding !== undefined && encoding !== "utf8" && encoding !== "utf-8") return r.unsupported(node, "The writable byte encoding is outside the modeled UTF-8 fragment.")
    if (isText(value) && value.open) r.issue(node, "A sampled string supplies the writable chunk size.")
    const size = state.decodeStrings ? encoder.encode(text).length : text.length
    return { size, chunk: state.decodeStrings ? buffer(vm, size, text) : value, encoding: state.decodeStrings ? "buffer" : (encoding ?? "utf8") }
  }
  if (isRef(value)) {
    const bytes = r.object(value).byteLength
    if (bytes !== undefined) return { size: bytes, chunk: value, encoding: "buffer" }
  }
  throw new RuntimeThrow(r.error("The writable chunk is not a string or Buffer"))
}

export const destroyStream = (vm: Vm, ref: Ref, error: Value, node: Node): Ref => {
  const r = vm.runtime
  const object = r.object(ref)
  const resource = object.emitter!
  const state = object.stream
  if (resource.destroyed) return ref
  resource.destroyed = true
  if (state !== undefined) {
    state.operations.push({ kind: "Close" })
    state.pressured = false
    state.buffered = 0
    state.waiting.length = 0
    state.readQueue.length = 0
    state.readLength = 0
  }
  if (error !== undefined && error !== null) {
    r.pipeOps.push({ kind: "DestinationDestroyed", destination: ref.id, error: r.identity(error) })
    r.record(node, "destroy with error", { stream: ref.id, error: describe(error) })
  }
  const forward = r.internal("internal stream close", [ref, error], async function* () {
    if (error !== undefined && error !== null) yield* emit(vm, ref, "error", [error], node)
    yield* emit(vm, ref, "close", [], node)
    for (const link of [...resource.pipeLinks, ...resource.incoming]) {
      link.active = false
      link.waiting = false
    }
    return undefined
  })
  r.enqueue("NextTick", forward, [], node)
  return ref
}

const finish = async function* (vm: Vm, ref: Ref, node: Node): Code<void> {
  const r = vm.runtime
  const state = stateOf(vm, ref, node)
  const object = r.object(ref).emitter!
  if (object.destroyed || !state.ready || state.writing || state.waiting.length > 0) return
  if (state.ending && !object.ended) {
    object.ended = true
    yield* emit(vm, ref, "finish", [], node)
  } else if (!state.ending && state.pressured && state.buffered === 0) {
    state.pressured = false
    state.operations.push({ kind: "Drain" })
    r.record(node, "drain capacity", { stream: ref.id })
    yield* emit(vm, ref, "drain", [], node)
  }
}

const scheduleFinish = (vm: Vm, ref: Ref, callback: Value, node: Node): void => {
  const r = vm.runtime
  const op = r.internal("internal after write", [ref, callback], async function* () {
    yield* finish(vm, ref, node)
    if (callable(callback)) yield* vm.invoke(callback, [], undefined, node)
    return undefined
  })
  r.enqueue("NextTick", op, [], node)
}

export const flush = async function* (vm: Vm, ref: Ref): Code<void> {
  const r = vm.runtime
  const object = r.object(ref)
  const state = object.stream!
  if (!state.ready) return
  const batch = state.waiting.shift()
  if (batch === undefined || object.emitter!.destroyed) return
  if (state.writev !== undefined && state.waiting.length > 0) return r.unsupported(batch.node, "The custom writev hook needs a modeled batch callback.")
  const { node, size, callback, chunk, encoding } = batch
  state.writing = true
  let sync = true
  let used = false
  const done = r.internal("internal write completion", [ref, callback, chunk], async function* (args) {
    if (used) return destroyStream(vm, ref, r.error("Callback called multiple times", "ERR_MULTIPLE_CALLBACK"), node)
    used = true
    state.writing = false
    if (object.emitter!.destroyed) return undefined
    state.buffered -= size
    state.operations.push({ kind: "Complete", bytes: size })
    r.record(node, "write completed", { stream: ref.id, bytes: size, buffered: state.buffered })
    if (args[0] !== undefined && args[0] !== null) {
      const failed = r.internal("internal failed write", [ref, callback, args[0]], async function* () {
        if (callable(callback)) yield* vm.invoke(callback, [args[0]], undefined, node)
        destroyStream(vm, ref, args[0], node)
        return undefined
      })
      if (sync) r.enqueue("NextTick", failed, [], node)
      else yield* vm.invoke(failed, [], undefined, node)
      return undefined
    }
    if (state.waiting.length > 0) yield* flush(vm, ref)
    if (sync) scheduleFinish(vm, ref, callback, node)
    else {
      yield* finish(vm, ref, node)
      if (callable(callback)) yield* vm.invoke(callback, [], undefined, node)
    }
    return undefined
  })
  const transport = object.emitter!.transport
  if (transport === "Transform" || transport === "PassThrough") {
    const readBefore = state.readLength
    const transformed = r.internal("internal transform result", [ref, done], async function* (args) {
      if (args[0] !== undefined && args[0] !== null) return yield* vm.invoke(done, [args[0]], undefined, node)
      if (args[1] !== undefined && args[1] !== null) readPush(vm, ref, args[1], node)
      if (state.readDone) r.enqueue("NextTick", done, [], node)
      else if (state.ending || state.readLength === readBefore || state.readLength < state.readHighWaterMark) yield* vm.invoke(done, [], undefined, node)
      else state.afterRead = done
      return undefined
    })
    if (transport === "PassThrough") yield* vm.invoke(transformed, [null, chunk], undefined, node)
    else if (callable(state.write)) yield* vm.invoke(state.write, [chunk, encoding, transformed], ref, node)
    else yield* vm.invoke(done, [r.error("The _transform() method is not implemented", "ERR_METHOD_NOT_IMPLEMENTED")], undefined, node)
  } else if (callable(state.write)) {
    yield* vm.invoke(state.write, [chunk, encoding, done], ref, node)
  } else if (object.emitter!.transport === "Socket" || object.emitter!.transport === "WriteStream") {
    r.enqueue("Poll", done, [], node)
  } else {
    yield* vm.invoke(done, [r.error("The _write() method is not implemented", "ERR_METHOD_NOT_IMPLEMENTED")], undefined, node)
  }
  sync = false
}

export const write = async function* (vm: Vm, ref: Ref, value: Value, encoding: Value, callback: Value, node: Node, report = true): Code<boolean> {
  const r = vm.runtime
  const object = r.object(ref)
  const state = stateOf(vm, ref, node)
  if (object.emitter!.destroyed || state.ending) {
    if (state.ending && !object.emitter!.destroyed) destroyStream(vm, ref, r.error("write after end", "ERR_STREAM_WRITE_AFTER_END"), node)
    return false
  }
  const part = chunkInfo(vm, state, value, encoding, node)
  if (report) {
    r.record(node, "write requested", { stream: ref.id, bytes: part.size, buffered: state.buffered, highWaterMark: state.highWaterMark, pressured: state.pressured })
    r.observe(
      STREAM,
      node,
      "writable backpressure",
      "The stream accepts this write with no earlier false write result still awaiting drain.",
      "This write proceeds before drain after an earlier write returned false.",
      constructor("CanWrite", seq(state.operations.map(encode)), state.highWaterMark),
      { stream: ref.id, highWaterMark: state.highWaterMark, operations: state.operations.slice(), bytes: part.size, buffered: state.buffered }
    )
  }
  state.buffered += part.size
  state.operations.push({ kind: "Enqueue", bytes: part.size })
  state.waiting.push({ chunk: part.chunk, size: part.size, encoding: part.encoding, node, callback: r.queueValue(callback, node) })
  if (!state.writing) yield* flush(vm, ref)
  const room = state.buffered === 0 || state.buffered < state.highWaterMark
  if (!room) state.pressured = true
  state.operations.push({ kind: "WriteResult" })
  r.record(node, "write result", { stream: ref.id, result: room && !object.emitter!.destroyed, buffered: state.buffered })
  return room && !object.emitter!.destroyed
}

export const endStream = async function* (vm: Vm, ref: Ref, args: readonly Value[], node: Node): Code<Ref> {
  const state = stateOf(vm, ref, node)
  const callback = args.find(callable)
  const chunk = args[0]
  if (chunk !== undefined && chunk !== null && !callable(chunk)) yield* write(vm, ref, chunk, typeof args[1] === "string" ? args[1] : undefined, undefined, node)
  if (callback !== undefined) yield* attach(vm, ref, "finish", callback, node, true, false, true)
  state.ending = true
  scheduleFinish(vm, ref, undefined, node)
  return ref
}

export const readPush = (vm: Vm, ref: Ref, chunk: Value, node: Node): boolean => {
  const state = stateOf(vm, ref, node)
  if (chunk === null) state.readDone = true
  else {
    state.readQueue.push(chunk)
    state.readLength += sizeOfRead(vm, state, chunk, node)
  }
  state.readRequested = false
  if (state.flowing) resume(vm, ref, node)
  return !state.readDone && (state.readLength < state.readHighWaterMark || state.readLength === 0)
}

const sizeOfRead = (vm: Vm, state: StreamState, chunk: Value, node: Node): number => {
  if (state.readObjectMode) return 1
  const text = textOf(chunk)
  if (text !== undefined) return encoder.encode(text).length
  const bytes = isRef(chunk) ? vm.runtime.object(chunk).byteLength : undefined
  return bytes ?? vm.runtime.unsupported(node, "Readable byte mode requires a string or Buffer chunk.")
}

export const resume = (vm: Vm, ref: Ref, node: Node): Ref => {
  const r = vm.runtime
  const state = stateOf(vm, ref, node)
  if (r.object(ref).emitter!.destroyed) return ref
  state.flowing = true
  if (state.flushing) return ref
  state.flushing = true
  const callback = r.internal("internal readable flow", [ref], async function* () {
    const alive = (): boolean => !r.object(ref).emitter!.destroyed && state.flowing && !state.flowBlocked
    try {
      while (alive()) {
        r.step(node)
        if (state.readQueue.length > 0) {
          const chunk = state.readQueue.shift()
          state.readLength -= sizeOfRead(vm, state, chunk, node)
          if (state.afterRead !== undefined && state.readLength < state.readHighWaterMark) {
            const done = state.afterRead
            delete state.afterRead
            yield* vm.invoke(done, [], undefined, node)
          }
          yield* emit(vm, ref, "data", [chunk], node)
        } else if (state.sourceItems !== undefined && state.readIndex < state.sourceItems.length) yield* emit(vm, ref, "data", [state.sourceItems[state.readIndex++]], node)
        else if (state.readDone || state.sourceItems !== undefined) {
          if (!state.endEmitted) {
            state.endEmitted = true
            yield* emit(vm, ref, "end", [], node)
          }
          break
        } else if (callable(state.read) && !state.readRequested) {
          state.readRequested = true
          yield* vm.invoke(state.read, [state.highWaterMark], ref, node)
        } else {
          const transport = r.object(ref).emitter!.transport
          if ((transport === "Readable" || transport === "Duplex") && state.read === undefined)
            destroyStream(vm, ref, r.error("The _read() method is not implemented", "ERR_METHOD_NOT_IMPLEMENTED"), node)
          break
        }
      }
    } finally {
      state.flushing = false
    }
    return undefined
  })
  r.enqueue("NextTick", callback, [], node)
  return ref
}

export const streamMethods = new Set(["write", "end", "destroy", "push", "resume", "pause", "connect"])

export const invokeStream = async function* (vm: Vm, ref: Ref, method: string, args: readonly Value[], node: Node): Code<Value> {
  const r = vm.runtime
  const target = targetEmitter(r, ref, node)
  if (method === "destroy") return destroyStream(vm, target, args[0], node)
  const state = stateOf(vm, target, node)
  switch (method) {
    case "write":
      return yield* write(vm, target, args[0], typeof args[1] === "string" ? args[1] : undefined, args.slice(1).find(callable), node)
    case "end":
      return yield* endStream(vm, target, args, node)
    case "push":
      return readPush(vm, target, args[0], node)
    case "resume":
      return resume(vm, target, node)
    case "pause":
      state.flowing = false
      return target
    case "connect": {
      const callback = args.find(callable)
      if (callback !== undefined) yield* attach(vm, target, "connect", callback, node, true, false, true)
      const open = r.internal("internal socket connect", [target], async function* () {
        if (r.object(target).emitter!.destroyed) return undefined
        if (r.choose("socket connect completion", 2) === 1) {
          const error = r.error("connect ECONNREFUSED", "ECONNREFUSED")
          destroyStream(vm, target, error, node)
        } else yield* emit(vm, target, "connect", [], node)
        return undefined
      })
      r.enqueue("Poll", open, [], node)
      return target
    }
    default:
      return r.unsupported(node, "Unsupported Node stream method " + method + ".")
  }
}
