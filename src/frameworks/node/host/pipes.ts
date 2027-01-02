import type { Node } from "../../../lang/ts"
import { attach, emit, targetEmitter } from "./emitter"
import { STREAM, callable, constructor, isRef, seq, type Code, type PipeLink, type PipeOp, type Ref, type Value } from "./model"
import type { Runtime } from "./runtime"
import { newPromise, settle } from "./scheduler"
import { destroyStream, endStream, resume, write } from "./streams"
import { objectOption, type Vm } from "./vm"

const connect = async function* (vm: Vm, source: Ref, destination: Ref, node: Node, pipeline: boolean, autoEnd: boolean): Code<PipeLink> {
  const r = vm.runtime
  const reader = r.object(source)
  const writer = r.object(destination)
  if (reader.stream === undefined || writer.stream === undefined) return r.unsupported(node, "A pipe endpoint is not a modeled Node stream.")
  const link: PipeLink = { source, destination, node, pipeline, autoEnd, active: true, waiting: false }
  reader.emitter!.pipeLinks.push(link)
  writer.emitter!.incoming.push(link)
  r.record(node, pipeline ? "connect pipeline" : "pipe stream", { source: source.id, destination: destination.id, autoEnd })
  const forward = r.internal("internal pipe data", [source, destination], async function* (args) {
    if (!link.active) return undefined
    const actualWrite = vm.get(destination, "write", node)
    const ok =
      callable(actualWrite) && !(actualWrite.kind === "native" && actualWrite.module === "stream" && actualWrite.name === "write")
        ? yield* vm.invoke(actualWrite, [args[0]], destination, node)
        : yield* write(vm, destination, args[0], undefined, undefined, node, false)
    if (ok === false && link.active) {
      link.waiting = true
      reader.stream!.flowBlocked = true
      r.record(node, "pipe waits for drain", { source: source.id, destination: destination.id })
    }
    return undefined
  })
  const afterDrain = r.internal("internal pipe drain", [source, destination], () => {
    if (!link.active || !link.waiting) return undefined
    link.waiting = false
    reader.stream!.flowBlocked = reader.emitter!.pipeLinks.some((other) => other.active && other.waiting)
    if (!reader.stream!.flowBlocked) resume(vm, source, node)
    return undefined
  })
  const end = r.internal("internal pipe end", [source, destination], async function* () {
    if (link.active && autoEnd) yield* endStream(vm, destination, [], node)
    else if (link.active) link.active = false
    return undefined
  })
  const onClose = r.internal("internal pipe close", [source, destination], () => {
    link.active = false
    link.waiting = false
    reader.stream!.flowBlocked = reader.emitter!.pipeLinks.some((other) => other.active && other.waiting)
    return undefined
  })
  yield* attach(vm, source, "data", forward, node, false, false, true)
  yield* attach(vm, source, "end", end, node, true, false, true)
  yield* attach(vm, destination, "drain", afterDrain, node, false, false, true)
  yield* attach(vm, destination, "close", onClose, node, true, false, true)
  yield* emit(vm, destination, "pipe", [source], node)
  if (reader.stream.endEmitted) r.enqueue("NextTick", end, [], node)
  else resume(vm, source, node)
  return link
}

export const pipe = async function* (vm: Vm, source: Ref, args: readonly Value[], node: Node): Code<Ref> {
  const destination = targetEmitter(vm.runtime, args[0], node)
  yield* connect(vm, source, destination, node, false, objectOption(vm, args[1], "end", node) !== false)
  return destination
}

export const unpipe = async function* (vm: Vm, source: Ref, args: readonly Value[], node: Node): Code<Ref> {
  const r = vm.runtime
  const target = args[0]
  const entry = r.object(source)
  for (const link of entry.emitter!.pipeLinks) {
    if (!link.active || (target !== undefined && (!isRef(target) || target.id !== link.destination.id))) continue
    link.active = false
    link.waiting = false
    yield* emit(vm, link.destination, "unpipe", [source], node)
    if (target !== undefined) break
  }
  if (entry.stream !== undefined) entry.stream.flowBlocked = entry.emitter!.pipeLinks.some((link) => link.active && link.waiting)
  return source
}

export const pipeline = async function* (vm: Vm, args: readonly Value[], node: Node, promises: boolean): Code<Value> {
  const r = vm.runtime
  const all = [...args]
  const callback = promises ? undefined : all.pop()
  if (!promises && !callable(callback)) return r.unsupported(node, "Callback pipeline requires a resolved completion function.")
  const supplied = all[0]
  const array = all.length === 1 && isRef(supplied) ? r.object(supplied).items : undefined
  const stages = (array ?? all).map((value) => targetEmitter(r, value, node))
  if (stages.length < 2) return r.unsupported(node, "Pipeline requires at least two resolved stream endpoints.")
  const end = stages.at(-1)!
  const promise = promises ? newPromise(r) : undefined
  const edges: PipeLink[] = []
  for (let i = 1; i < stages.length; i++) edges.push(yield* connect(vm, stages[i - 1]!, stages[i]!, node, true, true))
  let completed = false
  const completion = r.internal("internal pipeline completion", [...stages, callback, promise], async function* (values) {
    if (completed) return undefined
    completed = true
    const error = values[0]
    for (const edge of edges) {
      edge.active = false
      edge.waiting = false
    }
    if (error !== undefined) {
      for (const stage of stages) {
        destroyStream(vm, stage, error, node)
        r.pipeOps.push({ kind: "PipelineCompleted", destination: stage.id, error: r.identity(error) })
      }
    }
    if (promise !== undefined) settle(r, promise, error === undefined ? "resolved" : "rejected", error)
    if (callable(callback)) yield* vm.invoke(callback, [error === undefined ? undefined : error], undefined, node)
    return undefined
  })
  for (const stage of stages) yield* attach(vm, stage, "error", completion, node, false, true, true)
  yield* attach(vm, end, "finish", completion, node, true, false, true)
  return promise ?? end
}

const encode = (op: PipeOp): string => constructor(op.kind, op.kind === "PipeFailure" ? op.endpoint : op.destination, op.error)

export const finishPipes = (r: Runtime): void => {
  if (!r.enabled.has(STREAM)) return
  for (const { link, endpoint, other, offset } of r.pipeFaults) {
    const reason = r.pipeOps[offset]!.error
    const steps = r.pipeOps.slice(offset).filter((op, index) => op.error === reason && (index === 0 || (op.kind !== "PipeFailure" && op.destination === other)))
    r.observe(
      STREAM,
      link.node,
      endpoint === link.source.id ? "pipe source error" : "pipe destination error",
      "This connected stream failure reaches the other endpoint or the pipeline completion for it.",
      "A stream error terminates one pipe endpoint without reaching the other endpoint or a pipeline completion.",
      constructor("FailureConnected", seq(steps.map(encode)), endpoint, other),
      { source: link.source.id, destination: link.destination.id, failedEndpoint: endpoint, error: reason, stages: steps, pipeline: link.pipeline }
    )
  }
}
