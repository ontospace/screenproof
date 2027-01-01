import { flatMapAsync } from "../../../lang/ts/async"
import { lineOf, type TsNode } from "../../ast-utils"
import { cloneState, isKind, isReference, isScalar, issue, putProperty, unknown, type Effect, type ExecutionContext, type State, type Value } from "./execution-values"
import { JSX_EVENTS, STANDARD_EVENTS } from "./execution-context"

type Call = Extract<Effect, { kind: "call" }>
type Callback = Extract<Value, { kind: "function" }>
export type UiKind = "raf" | "event-handler" | "useLayoutEffect" | "render" | "task" | "function"
export interface Listener {
  readonly event: string
  readonly target: string
  readonly capture: boolean
  readonly passive: boolean | undefined
  readonly signal: string | undefined
  readonly callback: Value
  readonly eventId: string
}
export interface UiRun {
  readonly kind: UiKind
  readonly origin: TsNode | undefined
  readonly name: string
  readonly state: State
  readonly listener?: Listener
  readonly baseCount?: number
}
export interface Schedule {
  readonly runs: readonly UiRun[]
  readonly issues: readonly string[]
  readonly observedCardinality: boolean
}
interface Pending {
  readonly origin: TsNode
  readonly kind: UiKind
  readonly name: string
  readonly callback: Value
  readonly arguments: readonly Value[]
  readonly handle?: string
  readonly listener?: Listener
}
const NONCANCELABLE = new Set(["scroll", "resize", "mousemove", "pointermove"])
export const cancelableScroll = (name: string, target: string): boolean =>
  target !== "visualViewport" && !NONCANCELABLE.has(name) && (name === "wheel" || name === "touchstart" || name === "touchmove")
const ROOT_PASSIVE = new Set(["window", "document", "document.body"])

export const nodeLine = (node: TsNode): number => lineOf(node.getSourceFile(), node)
export const siteId = (node: TsNode): string => `${node.getSourceFile().fileName}:${node.pos}:${node.end}`
const targetName = (call: Call): string => call.receiver?.id ?? "unknown target"
const optionFields = (call: Call): ReadonlyMap<string, Value> | undefined =>
  isReference(call.args[2]) && call.args[2].kind === "object" ? (call.heap.get(call.args[2].id) ?? new Map()) : undefined
const callbackId = (value: Value): string =>
  isKind(value, "function") || isReference(value) || isKind(value, "unknown") ? value.id : isKind(value, "builtin") ? value.api : String(value)

const listenerFrom = (call: Call): Listener | undefined => {
  const event = call.args[0]
  if (typeof event !== "string" || !STANDARD_EVENTS.has(event)) return undefined
  const options = call.args[2]
  const fields = optionFields(call)
  const capture = typeof options === "boolean" ? options : Boolean(fields?.get("capture"))
  const specifiedPassive = fields?.get("passive")
  const target = targetName(call)
  const passive =
    specifiedPassive !== undefined
      ? isScalar(specifiedPassive)
        ? Boolean(specifiedPassive)
        : undefined
      : options === undefined || typeof options === "boolean" || fields !== undefined
        ? cancelableScroll(event, target) && ROOT_PASSIVE.has(target)
        : undefined
  const signalVal = fields?.get("signal")
  const signal = isReference(signalVal) && signalVal.kind === "signal" ? signalVal.id : undefined
  const callback = call.args[1]
  return { event, target, capture, passive, signal, callback, eventId: `dispatched ${event} at ${siteId(call.node)}` }
}
const listenerKey = (listener: Listener): string => JSON.stringify([listener.target, listener.event, listener.capture, callbackId(listener.callback)])
const handlerName = (base: string, cb: Value): string => {
  if (!isKind(cb, "function")) return base
  const name = cb.node.name
  return name ? `${base}:${name.getText()}` : base
}
const effectKey = (pending: Pending): string => `${pending.kind}:${siteId(pending.origin)}:${pending.listener?.capture ?? ""}`

type Snapshot = { readonly pending: Pending; readonly ambient: State; readonly group: number }
const queueAtBoundaries = (state: State): { readonly snapshots: Snapshot[]; readonly issues: string[] } => {
  const queue = new Map<string, Pending>()
  const snapshots: Snapshot[] = []
  const seen = new Set<string>()
  const issues: string[] = []
  const refs: Extract<Effect, { kind: "jsx" }>[] = []
  let heap: State["heap"] = new Map()
  let group = 0
  const capture = (ambient: State): void => {
    const id = group++
    for (const [key, pending] of queue) {
      if (seen.has(key)) continue
      if (pending.listener?.signal && heap.get(pending.listener.signal)?.get("aborted") === true) continue
      snapshots.push({ pending, ambient: { ...ambient, heap }, group: id })
      seen.add(key)
    }
  }
  for (const effect of state.effects) {
    if (effect.kind === "yield") {
      if (effect.mayRunTask) {
        heap = effect.ambient.heap
        capture(effect.ambient)
      }
      continue
    }
    if (effect.kind === "jsx") {
      if (effect.property === "ref" && effect.target && isReference(effect.value) && effect.value.kind === "react-ref") refs.push(effect)
      const event = JSX_EVENTS.get(effect.property)
      if (event && effect.value !== undefined && effect.value !== null) {
        queue.set(`jsx:${siteId(effect.node)}`, {
          origin: effect.node,
          kind: "event-handler",
          name: handlerName(event, effect.value),
          callback: effect.value,
          arguments: [{ kind: "event", id: `dispatched ${event} at ${siteId(effect.node)}` }],
        })
      }
      continue
    }
    if (effect.kind !== "call") continue
    heap = effect.heap
    const { api, args, result } = effect
    if (api === "dom.addEventListener" || api === "dom.removeEventListener") {
      const listener = listenerFrom(effect)
      if (listener === undefined) {
        if (typeof args[0] !== "string") issues.push(`Dynamic listener type at line ${nodeLine(effect.node)} cannot be resolved.`)
        continue
      }
      if (listener.callback === null || listener.callback === undefined) continue
      const key = listenerKey(listener)
      if (api === "dom.removeEventListener") queue.delete(key)
      else if (!queue.has(key) && (!listener.signal || heap.get(listener.signal)?.get("aborted") !== true)) {
        queue.set(key, {
          origin: effect.node,
          kind: "event-handler",
          name: handlerName(listener.event, listener.callback),
          callback: listener.callback,
          arguments: [{ kind: "event", id: listener.eventId }],
          listener,
        })
      }
    } else if (api === "controller.abort" && effect.receiver) {
      const id = `${effect.receiver.id}.signal`
      for (const [key, pending] of queue) if (pending.listener?.signal === id) queue.delete(key)
    } else if (api === "dom.dispatchEvent") {
      capture(state)
    } else if (api === "cancelAnimationFrame" || api === "clearTimeout" || api === "clearInterval") {
      if (isReference(args[0])) queue.delete(`handle:${args[0].id}`)
      else issues.push(`Cancellation handle at line ${nodeLine(effect.node)} cannot be resolved.`)
    } else {
      const kind: UiKind | undefined =
        api === "requestAnimationFrame"
          ? "raf"
          : api === "useLayoutEffect"
            ? "useLayoutEffect"
            : ["setTimeout", "setInterval", "queueMicrotask", "useEffect"].includes(api)
              ? "task"
              : undefined
      if (!kind) continue
      const callback = args[0]
      const key = isReference(result) ? `handle:${result.id}` : `${api}:${siteId(effect.node)}`
      const params = api === "requestAnimationFrame" ? [unknown("animation timestamp", "number")] : api === "setTimeout" || api === "setInterval" ? args.slice(2) : []
      queue.set(key, { origin: effect.node, kind, name: handlerName(api, callback), callback, arguments: params, ...(isReference(result) ? { handle: result.id } : {}) })
    }
  }
  const committed = { ...state }
  if (state.completion === "normal" && state.value !== undefined) {
    for (const ref of refs) if (isReference(ref.value)) putProperty(committed, ref.value, "current", ref.target)
  }
  heap = committed.heap
  capture(committed)
  return { snapshots, issues }
}

const runPending = async (ctx: ExecutionContext, snapshot: Snapshot, root: State = snapshot.ambient, accumulate = false): Promise<UiRun[]> => {
  const { pending } = snapshot
  const { heap } = root
  let { callback } = pending
  if (isReference(callback) && callback.kind === "object") callback = heap.get(callback.id)?.get("handleEvent")
  const next = cloneState(root)
  next.completion = "normal"
  next.value = undefined
  if (!accumulate) next.effects = []
  next.loops = []
  next.active = []
  next.heap = heap
  if (!accumulate) next.steps = 0
  const info = { kind: pending.kind, origin: pending.origin, name: pending.name, ...(pending.listener ? { listener: pending.listener } : {}) }
  if (!isKind(callback, "function")) {
    issue(next, `${pending.name} callback at line ${nodeLine(pending.origin)} cannot be resolved.`)
    return [{ ...info, state: next }]
  }
  return (await ctx.execFunction(next, callback as Callback, pending.arguments)).map((result) => {
    result.state.value = result.value
    return { ...info, state: result.state }
  })
}

const frameBatch = async (ctx: ExecutionContext, snapshots: readonly Snapshot[]): Promise<UiRun[]> => {
  const first = snapshots[0]
  if (first === undefined || snapshots.length < 2) return []
  let paths = [{ state: { ...cloneState(first.ambient), effects: [], steps: 0 } as State, count: 0 }]
  for (const snapshot of snapshots) {
    paths = await flatMapAsync(paths, async (path) => {
      const cancelled = path.state.effects.some(
        (effect) => effect.kind === "call" && effect.api === "cancelAnimationFrame" && isReference(effect.args[0]) && effect.args[0].id === snapshot.pending.handle
      )
      if (cancelled) return [path]
      const firstEffect = path.state.effects.length
      const results = await runPending(ctx, snapshot, path.state, true)
      return results.map((run) => {
        if (run.state.effects.slice(firstEffect).some((effect) => effect.kind === "yield"))
          issue(run.state, "Frame batch includes an asynchronous callback with unresolved continuation order.")
        return { state: run.state, count: path.count + 1 }
      })
    })
    if (paths.length > ctx.maxPaths) {
      ctx.truncated = true
      paths = paths.slice(0, ctx.maxPaths)
    }
  }
  return paths
    .filter((path) => path.count > 1)
    .map((path) => ({
      kind: "raf",
      origin: first.pending.origin,
      name: "requestAnimationFrame batch",
      state: path.state,
      baseCount: path.count,
    }))
}

export const scheduleRuns = async (ctx: ExecutionContext, roots: readonly State[]): Promise<Schedule> => {
  const runs: UiRun[] = []
  const issues = new Set<string>()
  const collect = async (root: State, seen: ReadonlySet<string>, depth: number): Promise<void> => {
    const { snapshots, issues: schedulingIssues } = queueAtBoundaries(root)
    for (const message of schedulingIssues) issues.add(message)
    const frames = new Map<number, Snapshot[]>()
    for (const snapshot of snapshots) {
      if (snapshot.pending.kind === "raf" && !seen.has(effectKey(snapshot.pending))) frames.set(snapshot.group, [...(frames.get(snapshot.group) ?? []), snapshot])
    }
    for (const batch of frames.values()) runs.push(...(await frameBatch(ctx, batch)))
    for (const snapshot of snapshots) {
      const key = effectKey(snapshot.pending)
      if (seen.has(key)) continue
      if (runs.length >= ctx.maxPaths * 3 || depth > 3) {
        issues.add("Browser task scheduling reached the trace bound.")
        return
      }
      for (const run of await runPending(ctx, snapshot)) {
        runs.push(run)
        await collect(run.state, new Set([...seen, key]), depth + 1)
      }
    }
  }
  for (const root of roots) {
    const render = root.effects.find((effect) => effect.kind === "jsx")
    runs.push(render ? { kind: "render", name: "JSX render", origin: render.node, state: root } : { kind: "function", name: "synchronous entry", origin: undefined, state: root })
    await collect(root, new Set(), 0)
  }
  if (ctx.truncated) issues.add("Execution exceeded the path bound.")
  return { runs, issues: [...issues], observedCardinality: ctx.observedCardinality }
}
