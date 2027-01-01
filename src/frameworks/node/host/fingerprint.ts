import { isRef, isText, callable, keyOf, type Cell, type Environment, type Stores, type Task, type Value, Uninitialized } from "./model"
import { describe, type Runtime } from "./runtime"

/** Canonical live graph. Traversal numbers retain aliases while ignoring garbage
 * from prior invocations. Internal continuations are opaque identity roots. */
export const fingerprint = (runtime: Runtime, microtasks: boolean): string => {
  const objects = new Map<number, number>()
  const environments = new Map<Environment, number>()
  const cells = new Map<Cell, number>()
  const functions = new Map<number, number>()
  const graph: unknown[] = []

  const link = <T>(table: Map<T, number>, key: T, body: () => unknown): number => {
    const old = table.get(key)
    if (old !== undefined) return old
    const id = graph.length
    table.set(key, id)
    graph.push(null)
    graph[id] = body()
    return id
  }

  const stores = (map: Stores): unknown => [...map].map(([id, entry]) => [value({ kind: "ref", id }), value(entry)])

  const environment = (env: Environment): number =>
    link(environments, env, () => [
      env.parent === undefined ? null : environment(env.parent),
      value(env.receiver),
      env.strict,
      env.receiverExact,
      [...env.readOnly].sort(),
      [...env.values.entries()]
        .sort(([a], [b]) => a.localeCompare(b))
        .map(([name, cell]) => [name, link(cells, cell, () => (cell.value === Uninitialized ? ["tdz"] : value(cell.value)))]),
    ])

  const value = (item: Value): unknown => {
    if (isText(item)) return ["text", item.open, item.parts]
    if (callable(item)) {
      if (item.kind === "native") return ["native", item.module, item.name]
      if (item.kind === "queued") return ["queued", value(item.target), stores(item.context)]
      if (item.kind === "internal") return ["internal", item.id, item.name, item.captures.map(value)]
      return [
        "function",
        link(functions, item.id, () =>
          item.kind === "bound"
            ? ["bound", value(item.target), value(item.receiver), item.dynamicReceiver, item.args.map(value), item.context === undefined ? null : stores(item.context)]
            : ["closure", keyOf(item.node), environment(item.env), stores(item.captured)]
        ),
      ]
    }
    if (!isRef(item)) return [typeof item, describe(item)]
    return [
      "ref",
      link(objects, item.id, () => {
        const entry = runtime.object(item)
        const emitter = entry.emitter
        const stream = entry.stream
        return [
          entry.tag,
          entry.module,
          [...entry.fields].map(([key, v]) => [key, value(v)]),
          [...(entry.bindings ?? [])].map(([key, cell]) => [key, link(cells, cell, () => (cell.value === Uninitialized ? ["tdz"] : value(cell.value)))]),
          entry.items?.map(value),
          entry.capture === undefined ? null : stores(entry.capture),
          entry.byteLength,
          entry.fault,
          entry.promise === undefined
            ? null
            : [entry.promise.status, value(entry.promise.result), entry.promise.observed, entry.promise.adopting, entry.promise.reactions.length > 0 ? item.id : null],
          emitter === undefined
            ? null
            : [
                emitter.transport,
                emitter.ended,
                emitter.destroyed,
                emitter.captureRejections,
                emitter.listeners.map((l) => [l.event, value(l.callback), l.once, keyOf(l.source)]),
                emitter.pipeLinks.map((l) => [l.active, l.waiting, l.autoEnd, l.pipeline, keyOf(l.node), value(l.destination)]),
                emitter.incoming.map((l) => [l.active, l.waiting, l.autoEnd, l.pipeline, keyOf(l.node), value(l.source)]),
              ],
          stream === undefined
            ? null
            : [
                stream.highWaterMark,
                stream.objectMode,
                stream.decodeStrings,
                stream.readHighWaterMark,
                stream.readObjectMode,
                stream.file,
                value(stream.write),
                value(stream.writev),
                value(stream.read),
                stream.ready,
                stream.buffered,
                stream.pressured,
                stream.writing,
                stream.flushing,
                stream.ending,
                stream.flowing,
                stream.flowBlocked,
                stream.waiting.map((w) => [value(w.chunk), w.size, value(w.encoding), keyOf(w.node), value(w.callback)]),
                stream.readQueue.map(value),
                stream.sourceItems?.map(value),
                stream.readIndex,
                stream.readRequested,
                stream.readDone,
                stream.endEmitted,
                stream.readLength,
                value(stream.afterRead),
              ],
        ]
      }),
    ]
  }

  const task = (entry: Task): unknown => [
    entry.phase,
    entry.phase === "NextTick" ? 0 : entry.id,
    value(entry.callback),
    entry.args.map(value),
    keyOf(entry.site),
    stores(entry.stores),
    stores(entry.intended),
    entry.request,
    entry.delay,
  ]

  const roots = [
    microtasks,
    runtime.thisPhase,
    runtime.patchLevel,
    runtime.now,
    runtime.request,
    stores(runtime.stores),
    stores(runtime.intended),
    [...runtime.modules].map(([path, env]) => [path, environment(env)]),
    [...runtime.resources].map(([key, entry]) => [key, value(entry)]),
    runtime.tasks.filter((entry) => !runtime.cancelledTasks.has(entry.id)).map(task),
  ]
  return JSON.stringify([roots, graph])
}
