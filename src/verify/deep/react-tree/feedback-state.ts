import { EVENT_TARGET } from "../../react/host-events"
import { loc, type Frame, type Value } from "../../react/model"
import { concrete, valueKey } from "../../react/values"
import type { FeedbackState } from "./feedback-schedule"

export const feedbackKey = (input: FeedbackState): string => snapshotFeedback(input).key

/** Alpha-rename allocations and lexical frames together so that all Object.is
 * relationships survive a comparison. The same graph marks the roots needed
 * on a later dispatch. Dead listener frames must not accumulate on every click.
 * Pending resumptions have opaque captured frames, so never collect or fold
 * a state containing them in the event search. */
export const snapshotFeedback = (input: FeedbackState, collect = false) => {
  const { tree, effects, state, attachments } = input
  const heap = new Map<string, [string, string, Value][]>()
  for (const [address, value] of state.heap) {
    const [parent, key] = JSON.parse(address) as [string, string]
    const fields = heap.get(parent) ?? []
    fields.push([address, key, value])
    heap.set(parent, fields)
  }
  const memory = new Map<string, Value>()
  const env = new Map<string, Value>()
  const captured = new Map<number, [string, string, Value][]>()
  for (const [address, value] of state.env) {
    const at = address.indexOf(":")
    const frame = Number(address.slice(0, at))
    if (!frame) env.set(address, value)
    else {
      const rows = captured.get(frame) ?? []
      rows.push([address, address.slice(at + 1), value])
      captured.set(frame, rows)
    }
  }
  const allocations = new Map<string, number>()
  const frames = new Map<number, number>()
  const frameKey = (frame: Frame): unknown => {
    if (frame.id === 0) return "module"
    const prior = frames.get(frame.id)
    if (prior !== undefined) return ["frame", prior]
    const id = frames.size
    frames.set(frame.id, id)
    const stored = (captured.get(frame.id) ?? []).map(([address, key, value]) => {
      env.set(address, value)
      return [key, visit(value)]
    })
    return [
      "frame",
      id,
      frame.fn && loc(frame.fn),
      frame.site && loc(frame.site),
      frame.lexical && [...frame.lexical],
      stored,
      frame.outer === undefined ? null : frameKey(frame.outer),
    ]
  }
  const ref = (id: string, body: () => unknown): unknown => {
    const found = allocations.get(id)
    if (found !== undefined) return ["reference", found]
    const token = allocations.size
    allocations.set(id, token)
    return ["allocate", token, body()]
  }
  // Promise results can themselves reference live promises or DOM
  // objects. Traverse them while marking their owner and preserve external
  // thenable outcomes across repeated subscriptions even without a local root.
  const reachable = new Set<string>()
  const settlement = (id: string): unknown => {
    const result = state.settled.get(id)
    if (!result) return undefined
    reachable.add(id)
    return [result.kind, visit(result.value)]
  }
  const visit = (raw: Value): unknown => {
    // A copied primitive can carry provenance from every previous render.
    // Only the current read site and runtime value participate in this state.
    if (raw.kind === "state-read") return ["state", raw.slot, raw.path, visit(concrete(raw.current))]
    if (raw.kind === "context-read") return ["context", raw.context, visit(concrete(raw.current))]
    const v = concrete(raw)
    switch (v.kind) {
      case "atom":
        if (!heap.has(v.id)) return valueKey(v)
        return ref(v.id, () => [
          "input",
          v.id,
          (heap.get(v.id) ?? []).map(([address, key, value]) => {
            memory.set(address, value)
            return [key, visit(value)]
          }),
        ])
      case "heap":
        return ref(v.id, () => [
          v.type,
          v.intrinsic,
          (heap.get(v.id) ?? []).map(([address, key, value]) => {
            memory.set(address, value)
            return [key, visit(value)]
          }),
        ])
      case "function":
        return ref(v.id, () => [loc(v.node), frameKey(v.outer)])
      case "component":
        return ref(v.id, () => ["component", visit(v.fn), v.comparator === undefined ? null : visit(v.comparator)])
      case "api":
        return ["api", v.name, v.owner, v.receiver === undefined ? null : visit(v.receiver)]
      case "calc":
        return [v.op, ...v.args.map(visit)]
      case "list":
        return ref(v.id, () => [
          "list",
          v.site,
          v.materialized?.map(visit),
          v.trials.map((t) => [visit(t.item), visit(t.index), visit(t.output), t.length && visit(t.length), t.choices.map((c) => [visit(c.test), c.positive])]),
        ])
      case "promise":
        return ref(v.id, () => ["promise", state.localPromises?.has(v.id) ? null : v.id, visit(v.result), v.resource, v.rejected, v.pending, settlement(v.id)])
      case "jsx":
        return ref(v.id, () => [
          "jsx",
          loc(v.node),
          v.tag,
          v.type === undefined ? null : visit(v.type),
          [...v.props].map(([name, value]) => [name, visit(value)]),
          v.children.map(visit),
        ])
      default:
        return valueKey(v)
    }
  }
  const fibers = tree.fibers.map((f) => [
    f.id,
    f.hidden,
    visit(f.closure),
    f.wrapper && visit(f.wrapper),
    f.element && visit(f.element),
    f.lineage.map(visit),
    f.state.contexts.map((c) => [loc(c.node), visit(c.context)]),
    [...(f.state.contextValues ?? [])].map(([key, v]) => [key, visit(v)]),
    f.state.stores.map((s) => [loc(s.node), s.server, visit(s.read)]),
    f.hooks.map((h) => [loc(h.node), h.slot, h.timing, h.role, visit(h.callback), h.deps?.map(visit)]),
    f.view.args.map(visit),
    f.view.output === undefined ? null : visit(f.view.output),
    [...f.state.stateSlots].map(([slot, value]) => [slot, visit(value)]),
    [...f.state.stateReducers].map(([slot, reducer]) => [slot, visit(reducer)]),
    [...f.state.refSlots].map(([slot, value]) => [slot, visit(value)]),
    [...f.state.memoSlots].map(([slot, entry]) => [slot, visit(entry.value), entry.deps.map(visit)]),
  ])
  const installed = [...effects].map(([slot, entry]) => [
    slot,
    loc(entry.hook.node),
    entry.hook.timing,
    entry.hook.deps?.map(visit),
    visit(entry.cleanup),
    visit(entry.hook.callback),
    frameKey(entry.hook.frame),
  ])
  const environment = [...state.env].filter(([key]) => key.startsWith("0:") || key.startsWith("module-default:")).map(([key, value]) => [key, visit(value)])
  const queue = state.updates.map((update) => [update.slot, visit(update.value), update.phase, update.owner])
  const constraints = [...state.choices.values()].map((choice) => [visit(choice.test), choice.positive])
  const pending = state.deferred.map((task) => [task.resource, task.waitsFor, task.description, loc(task.node)])
  const siblings = tree.siblings.map((row) => [row.parent, row.id, row.position, row.keyed, visit(row.node), visit(row.key)])
  const connected = [...(attachments ?? [])].map(([id, record]) => [id, visit(record.ref), visit(record.value), record.cleanup && visit(record.cleanup)])
  const hosts = tree.hosts.map((h) => [h.id, h.hidden, visit(h.node), h.lineage.map(visit)])
  const settlements = [...state.settled.keys()].filter((id) => !state.localPromises?.has(id)).map((id) => [id, settlement(id)])
  const bindings: unknown[] = []
  for (const [id, fields] of heap)
    for (const [address, key, value] of fields)
      if (key === EVENT_TARGET) {
        // A target synthesized only for event delivery has no observable
        // identity once its last alias dies. Keep any DOM property written
        // by the program, and every target captured by a ref or closure.
        if (collect && !state.deferred.length && value.kind === "heap" && !allocations.has(value.id) && !state.writtenHostTargets?.has(value.id)) continue
        memory.set(address, value)
        bindings.push([id, visit(value)])
      }
  const resources = [...state.resources].map(([id, r]) => [id, r.api, r.active, r.owner, r.controller, visit(r.receiver), r.args.map(visit), r.capture && visit(r.capture)])
  const key = JSON.stringify([
    fibers,
    siblings,
    hosts,
    connected,
    bindings,
    installed,
    environment,
    queue,
    constraints,
    pending,
    resources,
    settlements,
    [...state.initializedModules],
  ])
  if (!collect || pending.length) return { key, input }
  // Retain heap order because it determines own-property enumeration.
  const live = {
    ...state,
    heap: new Map([...state.heap].filter(([k]) => memory.has(k))),
    env,
    settled: new Map([...state.settled].filter(([id]) => reachable.has(id))),
    localPromises: new Set([...(state.localPromises ?? [])].filter((id) => reachable.has(id))),
    trace: [],
    observed: [],
    refWrites: [],
    refReads: new Set<string>(),
    events: [],
    dispatchTrace: [],
    writtenHostTargets: new Set([...(state.writtenHostTargets ?? [])].filter((id) => allocations.has(id))),
  }
  return { key, input: { ...input, state: live } }
}
