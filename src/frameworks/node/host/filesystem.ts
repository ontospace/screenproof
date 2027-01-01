import { TextDecoder, TextEncoder } from "node:util"
import { posix as path } from "node:path"
import type { Node } from "../../../lang/ts"
import { emit } from "./emitter"
import { FILE, RuntimeThrow, callable, constructor, isRef, isText, seq, textOf, type Ref, type Value } from "./model"
import { describe, type Runtime } from "./runtime"
import { newPromise, settle } from "./scheduler"
import { buffer, destroyStream, flush, newStream, readPush } from "./streams"
import { objectOption, type Vm } from "./vm"

type FileOp = { readonly kind: "Observation" | "Change"; readonly path: number; readonly present: boolean }
interface Observation {
  readonly node: Node
  readonly path: string
  readonly trace: readonly FileOp[]
  readonly initial: boolean
  readonly error?: Ref
  readonly result: string
}
interface FileState {
  readonly initial: Map<string, boolean>
  readonly operations: Map<string, FileOp[]>
  readonly outcomes: Observation[]
  readonly checked: Map<string, { readonly request: number; readonly current: Value }>
}

const states = new WeakMap<Runtime, FileState>()
const files = (r: Runtime): FileState => {
  const state = states.get(r) ?? { initial: new Map(), operations: new Map(), outcomes: [], checked: new Map() }
  states.set(r, state)
  return state
}

const resolvedPath = (r: Runtime, value: Value, node: Node): string => {
  const text = textOf(value)
  if (text === undefined) return r.unsupported(node, "The file path is not a resolved string or a modeled file descriptor.")
  if (text.includes("\0")) throw new RuntimeThrow(r.error("File paths cannot contain a NUL", "ERR_INVALID_ARG_VALUE"))
  if (text.length === 0) throw new RuntimeThrow(r.error("File path is empty", "ENOENT"))
  if (isText(value) && value.open) r.issue(node, "The filesystem projection uses a sampled path value and POSIX path syntax.")
  return path.resolve("/screenproof-project", text)
}

const entity = (r: Runtime, text = "existing file"): Ref => {
  const ref = r.alloc("object")
  r.object(ref).fields.set("contents", text)
  return ref
}

const worldKey = (file: string): string => "filesystem:" + file

const world = (r: Runtime, file: string, node: Node): Ref | undefined => {
  const state = files(r)
  if (!state.initial.has(file)) {
    const present = r.choose("initial existence of " + file, 2) === 1
    state.initial.set(file, present)
    r.resources.set(worldKey(file), present ? entity(r) : undefined)
    r.record(node, "filesystem initial state", { path: file, exists: present })
  }
  const value = r.resources.get(worldKey(file))
  return isRef(value) ? value : undefined
}

const addOp = (r: Runtime, file: string, kind: FileOp["kind"], present: boolean): void => {
  const operations = files(r).operations.get(file) ?? []
  operations.push({ kind, path: r.symbol("file-path:" + file), present })
  files(r).operations.set(file, operations)
}

const change = (r: Runtime, file: string, value: Ref | undefined, node: Node, external = false): void => {
  r.resources.set(worldKey(file), value)
  addOp(r, file, "Change", value !== undefined)
  r.record(node, external ? "external filesystem transition" : "filesystem operation transition", { path: file, exists: value !== undefined, file: value?.id })
}

const checkedFile = (r: Runtime, file: string, node: Node): boolean => {
  const current = world(r, file, node)
  addOp(r, file, "Observation", current !== undefined)
  files(r).checked.set(file, { request: r.request, current })
  r.resources.set("file-check-request:" + file, r.request)
  r.record(node, "observe file existence", { path: file, exists: current !== undefined, file: current?.id })
  return current !== undefined
}

const elsewhere = (r: Runtime, file: string, node: Node, current: Ref | undefined): Ref | undefined => {
  const check = files(r).checked.get(file)
  if (check === undefined || check.request !== r.request || check.current !== current || r.choose("filesystem change between observation and use of " + file, 2) === 0)
    return current
  const updated = current === undefined ? entity(r, "new file") : undefined
  change(r, file, updated, node, true)
  return updated
}

const option = (vm: Vm, value: Value, key: string, node: Node): Value => (typeof value === "string" && key === "encoding" ? value : objectOption(vm, value, key, node))

const handler = (r: Runtime, value: Value): Ref | undefined => {
  if (typeof value === "number") {
    const descriptor = r.resources.get("descriptor:" + value)
    return isRef(descriptor) ? descriptor : undefined
  }
  if (!isRef(value)) return undefined
  const opened = r.object(value).fields.get("descriptor")
  return isRef(opened) ? opened : undefined
}

const openFlags = (vm: Vm, raw: Value, fallback: string, node: Node): string => {
  const flags = raw === undefined ? fallback : textOf(raw)
  if (flags === undefined || !["r", "r+", "w", "wx", "w+", "wx+", "a", "ax", "a+", "ax+"].includes(flags))
    return vm.runtime.unsupported(node, "The file open flags are outside the modeled existence and exclusivity modes.")
  return flags
}

interface Outcome {
  readonly data: Value
  readonly error?: Ref
}

const failure = (r: Runtime, reason: string, file: string, node: Node): Outcome => ({
  data: undefined,
  error: r.error(reason + ": " + file, reason, r.sourceId(node)),
})

const perform = (vm: Vm, op: string, args: readonly Value[], node: Node, handles: boolean): Outcome => {
  const r = vm.runtime
  const desc = handler(r, args[0])
  const closedHandle = isRef(args[0]) && r.object(args[0]).tag === "filehandle" && desc === undefined
  if (op === "close") {
    if (typeof args[0] === "number" && desc !== undefined) r.resources.delete("descriptor:" + args[0])
    else if (isRef(args[0]) && desc !== undefined) r.object(args[0]).fields.delete("descriptor")
    else return failure(r, "EBADF", "file descriptor", node)
    return { data: undefined }
  }
  if (closedHandle || (desc === undefined && typeof args[0] === "number")) return failure(r, "EBADF", "file descriptor", node)
  const file = desc === undefined ? resolvedPath(r, args[0], node) : undefined
  if (op === "exists" || op === "access") {
    if (file === undefined) return r.unsupported(node, "File access requires a path.")
    if (op === "access" && args[1] !== undefined && args[1] !== 0) return r.unsupported(node, "Permission-based fs.access needs the corresponding filesystem permissions.")
    const exists = checkedFile(r, file, node)
    return op === "exists" ? { data: exists } : exists ? { data: undefined } : failure(r, "ENOENT", file, node)
  }
  const check = file === undefined ? undefined : files(r).checked.get(file)
  const underlying = desc === undefined ? undefined : r.object(desc).fields.get("file")
  let current = file === undefined ? (isRef(underlying) ? underlying : undefined) : world(r, file, node)
  if (file !== undefined && check?.request === r.request) current = elsewhere(r, file, node, current)
  const operations = file === undefined ? [] : [...(files(r).operations.get(file) ?? [])]
  const report = (outcome: Outcome): Outcome => {
    r.record(node, "filesystem " + op + " result", {
      path: file,
      descriptor: desc?.id,
      file: current?.id,
      error: outcome.error === undefined ? undefined : vm.get(outcome.error, "code", node),
    })
    if (file !== undefined && check?.request === r.request && operations.length > 0)
      files(r).outcomes.push({
        node,
        path: file,
        trace: operations,
        initial: files(r).initial.get(file)!,
        result: op,
        ...(outcome.error === undefined ? {} : { error: outcome.error }),
      })
    if (outcome.error !== undefined) r.inspectedErrors.delete(outcome.error.id)
    return outcome
  }
  if (op === "open" || op === "writeFile" || op === "appendFile") {
    const flags = openFlags(vm, op === "open" ? args[1] : option(vm, args[2], "flag", node), op === "open" ? "r" : op === "appendFile" ? "a" : "w", node)
    if (current !== undefined && flags.includes("x") && desc === undefined) return report(failure(r, "EEXIST", file!, node))
    if (current === undefined) {
      if (flags.startsWith("r") || file === undefined) return report(failure(r, "ENOENT", file ?? "file descriptor", node))
      current = entity(r, "")
      change(r, file, current, node)
    }
    const contents = r.object(current).fields
    if (op === "open") {
      const descriptor = r.alloc("object")
      r.object(descriptor).fields.set("file", current)
      r.object(descriptor).fields.set("mode", flags)
      r.object(descriptor).fields.set("offset", 0)
      if (flags.startsWith("w")) contents.set("contents", "")
      if (handles) {
        const handle = r.alloc("filehandle")
        r.object(handle).fields.set("descriptor", descriptor)
        return report({ data: handle })
      }
      const fd = r.id() + 2
      r.resources.set("descriptor:" + fd, descriptor)
      return report({ data: fd })
    }
    const data = textOf(args[1]) ?? (isRef(args[1]) && r.object(args[1]).tag === "buffer" ? r.object(args[1]).fields.get("text") : undefined)
    if (typeof data !== "string") return r.unsupported(node, "The write contents are not a modeled string or Buffer.")
    const mode = desc === undefined ? flags : textOf(r.object(desc).fields.get("mode"))!
    if (mode === "r") return report(failure(r, "EBADF", file ?? "file descriptor", node))
    const old = textOf(contents.get("contents")) ?? ""
    const offset = desc === undefined ? 0 : Number(r.object(desc).fields.get("offset"))
    const bytes = new TextEncoder().encode(old)
    const insert = new TextEncoder().encode(data)
    if (mode.startsWith("a") || op === "appendFile") {
      contents.set("contents", old + data)
      if (desc !== undefined) r.object(desc).fields.set("offset", bytes.length + insert.length)
    } else if (desc === undefined && mode.startsWith("w")) contents.set("contents", data)
    else {
      const updated = new Uint8Array(Math.max(bytes.length, offset + insert.length))
      updated.set(bytes)
      updated.set(insert, offset)
      contents.set("contents", new TextDecoder().decode(updated))
      if (desc !== undefined) r.object(desc).fields.set("offset", offset + insert.length)
    }
    return report({ data: undefined })
  }
  if (current === undefined) return report(failure(r, "ENOENT", file ?? "file descriptor", node))
  if (op === "unlink") {
    if (file === undefined) return r.unsupported(node, "unlink requires a path.")
    const result = report({ data: undefined })
    change(r, file, undefined, node)
    return result
  }
  if (op !== "readFile") return r.unsupported(node, "Unsupported filesystem operation " + op + ".")
  if (desc !== undefined && !String(r.object(desc).fields.get("mode")).includes("+") && r.object(desc).fields.get("mode") !== "r")
    return report(failure(r, "EBADF", "file descriptor", node))
  const bufferContent = new TextEncoder().encode(String(r.object(current).fields.get("contents")))
  const offset = desc === undefined ? 0 : Number(r.object(desc).fields.get("offset"))
  const bytes = bufferContent.subarray(offset)
  if (desc !== undefined) r.object(desc).fields.set("offset", bufferContent.length)
  const content = new TextDecoder().decode(bytes)
  const encoding = option(vm, args[1], "encoding", node)
  if (encoding !== undefined && encoding !== null && encoding !== "utf8" && encoding !== "utf-8")
    return r.unsupported(node, "The file read encoding is outside the modeled UTF-8 fragment.")
  return report({ data: encoding == null ? buffer(vm, bytes.length, content) : content })
}

const operations = new Set(["exists", "access", "open", "close", "readFile", "writeFile", "appendFile", "unlink"])
export const fsMethod = (name: string): boolean => operations.has(name.replace(/Sync$/, "")) || name === "createReadStream" || name === "createWriteStream"

export const filesystem = (vm: Vm, namespace: string, method: string, args: readonly Value[], node: Node): Value => {
  const r = vm.runtime
  const promises = namespace === "fs/promises"
  const sync = method.endsWith("Sync")
  const op = sync ? method.slice(0, -4) : method
  if (op === "createReadStream" || op === "createWriteStream") return fileStream(vm, op, args, node)
  if (!operations.has(op)) return r.unsupported(node, "Unsupported filesystem method " + method + ".")
  if (sync) {
    const result = perform(vm, op, args, node, false)
    if (result.error !== undefined) throw new RuntimeThrow(result.error)
    return result.data
  }
  const cb = !promises ? args.at(-1) : undefined
  if (!promises && !callable(cb)) return r.unsupported(node, "The filesystem callback has no resolved callable.")
  const promise = promises ? newPromise(r) : undefined
  const input = promises ? args : args.slice(0, -1)
  const complete = r.internal("internal filesystem completion", [...args, promise], async function* () {
    const result = perform(vm, op, input, node, promises)
    if (promise !== undefined) {
      settle(r, promise, result.error === undefined ? "resolved" : "rejected", result.error ?? result.data)
    } else if (callable(cb)) {
      const called = yield* vm.invoke(cb, op === "exists" ? [result.data] : [result.error ?? null, result.data], undefined, node)
      const fault = result.error
      const done = (): void => {
        if (fault !== undefined && r.inspectedErrors.has(fault.id)) r.handledErrors.add(fault.id)
      }
      const waiting = isRef(called) ? r.object(called).promise : undefined
      if (waiting?.status === "pending")
        waiting.reactions.push((after) => {
          if (after.status === "resolved") done()
        })
      else if (waiting === undefined || waiting.status === "resolved") done()
    }
    return undefined
  })
  r.enqueue("Poll", complete, [], node)
  return promise
}

const fileStream = (vm: Vm, op: string, args: readonly Value[], node: Node): Ref => {
  const r = vm.runtime
  const reading = op === "createReadStream"
  const file = resolvedPath(r, args[0], node)
  const options = args[1]
  if (objectOption(vm, options, "fd", node) !== undefined) return r.unsupported(node, "A stream with a preopened descriptor needs its descriptor lifetime.")
  if (objectOption(vm, options, "start", node) !== undefined || objectOption(vm, options, "end", node) !== undefined || objectOption(vm, options, "fs", node) !== undefined)
    return r.unsupported(node, "The file stream needs a ranged read or custom filesystem backend.")
  const tuning = r.alloc("object")
  if (isRef(options)) for (const [key, entry] of r.object(options).fields) r.object(tuning).fields.set(key, entry)
  let fd: Value
  if (!reading) {
    const writeChunk = r.internal("internal filesystem stream write", [], (values) => {
      const cb = values[2]
      if (!callable(cb)) return r.unsupported(node, "The file stream has no write completion callback.")
      const finished = r.internal("internal file chunk result", [values[0], cb, fd], async function* () {
        const selected = perform(vm, "writeFile", [fd, values[0]], node, false)
        yield* vm.invoke(cb, [selected.error], undefined, node)
        return undefined
      })
      r.enqueue("Poll", finished, [], node)
      return undefined
    })
    r.object(tuning).fields.set("write", writeChunk)
  }
  const stream = newStream(vm, reading ? "ReadStream" : "WriteStream", tuning, node, undefined, file)
  const complete = r.internal("internal file stream open", [stream, ...args], async function* () {
    const result = perform(vm, "open", [args[0], objectOption(vm, options, "flags", node) ?? (reading ? "r" : "w")], node, false)
    if (result.error !== undefined) {
      destroyStream(vm, stream, result.error, node)
      return undefined
    }
    fd = result.data
    r.object(stream).fields.set("fd", fd)
    yield* emit(vm, stream, "open", [fd], node)
    yield* emit(vm, stream, "ready", [], node)
    if (reading) {
      const read = r.internal("internal file stream read", [fd, stream], () => {
        const payload = perform(vm, "readFile", [fd, options], node, false)
        if (payload.error !== undefined) destroyStream(vm, stream, payload.error, node)
        else {
          if (payload.data !== undefined) readPush(vm, stream, payload.data, node)
          readPush(vm, stream, null, node)
        }
        return undefined
      })
      r.enqueue("Poll", read, [], node)
    } else {
      const state = r.object(stream).stream!
      state.ready = true
      yield* flush(vm, stream)
    }
    return undefined
  })
  r.enqueue("Poll", complete, [], node)
  return stream
}

export const fileHandle = (vm: Vm, receiver: Ref, method: string, args: readonly Value[], node: Node): Value => filesystem(vm, "fs/promises", method, [receiver, ...args], node)

export const finishFiles = (r: Runtime): void => {
  if (!r.enabled.has(FILE)) return
  for (const item of files(r).outcomes) {
    const id = r.symbol("file-path:" + item.path)
    const recovered = item.error !== undefined && r.handledErrors.has(item.error.id) && !r.escapedErrors.has(item.error.id)
    const op = seq(item.trace.map((step) => constructor(step.kind, step.path, step.present)))
    r.observe(
      FILE,
      item.node,
      "filesystem " + item.result + " consistency",
      "The use observes the checked existence or handles the file operation's changed-existence error.",
      "A file changes existence after the check and the later operation relies on that stale check.",
      constructor("FileOutcomeStable", op, id, item.initial, recovered),
      { path: item.path, pathId: id, operation: item.result, initial: item.initial, filesystem: item.trace, error: describe(item.error), recovered }
    )
  }
}
