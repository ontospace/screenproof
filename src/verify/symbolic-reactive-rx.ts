import type { Flow, Operation, PathModel, PathState } from "./symbolic-reactive-path-state"
import { unresolved } from "./symbolic-reactive-path-state"
import { constantValue, pathValue, type PathValue, type RxPlan } from "./symbolic-reactive-path-values"

const FLATTEN = {
  switchMap: "SwitchMap",
  concatMap: "ConcatMap",
  mergeMap: "MergeMap",
  exhaustMap: "ExhaustMap",
} as const
const PIPED = new Set(["takeUntil", "takeUntilDestroyed", "map", "filter", "take", "first", "finalize", "delay", "delayWhen", "observeOn"])
const SOURCES = new Set(["Subject", "BehaviorSubject", "ReplaySubject", "Observable", "of", "from", "defer", "interval", "timer"])

type Stream = Extract<PathValue, { kind: "observable" }>
type Operator = Extract<PathValue, { kind: "rx-operator" }>
type RxSourceKind = "synchronous" | "behavior-subject" | "known-async" | "external-unknown"

const sourceKindsById = new WeakMap<PathModel, Map<number, RxSourceKind>>()
const streamKinds = new WeakMap<Stream, RxSourceKind>()
const pendingBounds = new WeakMap<Stream, string>()

const markStream = (m: PathModel, stream: Stream, kind: RxSourceKind, recordId = true): Stream => {
  streamKinds.set(stream, kind)
  if (recordId) {
    let byId = sourceKindsById.get(m)
    if (byId === undefined) {
      byId = new Map()
      sourceKindsById.set(m, byId)
    }
    byId.set(stream.id, kind)
  }
  return stream
}

const getSourceKind = (m: PathModel, stream: Stream): RxSourceKind => {
  if (stream.synchronous) return "synchronous"
  return streamKinds.get(stream) ?? sourceKindsById.get(m)?.get(stream.id) ?? "external-unknown"
}

export const rxStream = (m: PathModel, synchronous = false): Stream => ({ kind: "observable", id: m.nextId++, synchronous, managed: false })
const done = (state: PathState, value = pathValue(undefined)): readonly Flow[] => [{ state, value }]

const boundEmission = (m: PathModel, stream: Stream, count: number | undefined, opLabel: string): Stream | string => {
  if (count === undefined || Number.isNaN(count)) return `${opLabel} count is not a static finite bound`
  if (count <= 0) return markStream(m, { ...stream, synchronous: true }, "synchronous", false)
  if (count === Infinity) return stream
  if (!Number.isSafeInteger(count)) return `${opLabel} count is not a safe integer bound`
  const kind = getSourceKind(m, stream)
  if (kind === "synchronous") return markStream(m, { ...stream, synchronous: true }, "synchronous", false)
  if (kind === "behavior-subject") {
    return count === 1 ? markStream(m, { ...stream, synchronous: true }, "synchronous", false) : markStream(m, { ...stream, synchronous: false }, "known-async", false)
  }
  if (kind === "known-async") return stream
  const next = markStream(m, { ...stream }, "external-unknown", false)
  pendingBounds.set(next, `${opLabel} completion depends on whether the upstream observable emits before teardown`)
  return next
}

const transform = (m: PathModel, stream: Stream, op: Operator): Stream | string => {
  const first = op.args[0]
  if (op.name in FLATTEN) {
    if (stream.flatten !== undefined || first?.kind !== "closure") return "Flattening operator does not have a single resolved project function"
    const concurrency = op.args[1] === undefined ? undefined : constantValue(op.args[1])?.value
    if (op.name === "mergeMap" && op.args.length > 1 && (typeof concurrency !== "number" || concurrency < 1))
      return "mergeMap uses an unmodeled concurrency limit or result selector"
    const kind = op.name === "mergeMap" && concurrency === 1 ? "ConcatMap" : FLATTEN[op.name as keyof typeof FLATTEN]
    const flatten: RxPlan = { op: kind, project: first, ...(typeof concurrency === "number" ? { limit: concurrency } : {}) }
    return markStream(m, { ...stream, synchronous: false, flatten }, "known-async", false)
  }
  if (op.name === "takeUntilDestroyed") {
    if (first?.kind !== "destroy-ref" && !(first === undefined && m.angularOwner)) return "takeUntilDestroyed has no modeled Angular injection context"
    return markStream(m, { ...stream, managed: true }, getSourceKind(m, stream), false)
  }
  if (op.name === "takeUntil") {
    if (first?.kind !== "observable") return "takeUntil notifier identity cannot be resolved"
    const next = markStream(m, { ...stream, notifier: first.id }, getSourceKind(m, stream), false)
    const pending = pendingBounds.get(stream)
    if (pending !== undefined) pendingBounds.set(next, pending)
    return next
  }
  if (op.name === "take") {
    const raw = first === undefined ? undefined : constantValue(first)?.value
    return boundEmission(m, stream, typeof raw === "number" ? raw : undefined, "take")
  }
  if (op.name === "first") {
    if (op.args.length === 0 || (first !== undefined && first.kind === "literal" && first.value === undefined)) return boundEmission(m, stream, 1, "first()")
    const kind = getSourceKind(m, stream)
    if (kind === "known-async") return stream
    return "first(predicate) completion depends on whether an emitted value matches the predicate before teardown"
  }
  return `RxJS operator "${op.name}" has no modeled ordering or teardown contract`
}

export const releaseSubscription = (s: PathState, id: number, visited = new Set<number>()): void => {
  if (visited.has(id)) return
  visited.add(id)
  s.live.delete(id)
  s.managed.delete(id)
  s.subscriptions.delete(id)
  const children = s.composite.get(id)
  s.composite.delete(id)
  for (const child of children ?? []) releaseSubscription(s, child, visited)
}

export const applyRxOperation = (m: PathModel, op: Operation, args: readonly PathValue[], s: PathState): readonly Flow[] => {
  const first = args[0]
  if (op.name in FLATTEN || PIPED.has(op.name)) return done(s, { kind: "rx-operator", name: op.name, args })
  if (SOURCES.has(op.name)) {
    const stream = rxStream(m, op.name === "of")
    const kind: RxSourceKind =
      op.name === "of" ? "synchronous" : op.name === "BehaviorSubject" ? "behavior-subject" : op.name === "from" || op.name === "defer" ? "external-unknown" : "known-async"
    return done(s, markStream(m, stream, kind))
  }
  if (op.name === "DestroyRef") {
    if (m.angularOwner !== true) return [unresolved(s, "DestroyRef injection is outside the modeled owner")]
    return done(s, { kind: "destroy-ref", id: 0 })
  }
  if (op.name === "Subscription") {
    const id = m.nextId++
    s.composite.set(id, new Set())
    return done(s, { kind: "resource", id, name: "subscription-group" })
  }
  if (op.name === "pipe") {
    let stream = first?.kind === "observable" ? first : undefined
    if (stream === undefined && args.slice(1).some((o) => o.kind === "rx-operator")) stream = rxStream(m)
    if (stream === undefined) return [unresolved(s, "pipe receiver has no RxJS type or bound RxJS operator")]
    for (const o of args.slice(1)) {
      if (o.kind !== "rx-operator") return [unresolved(s, "RxJS pipeline contains an unresolved operator")]
      const value = transform(m, stream, o)
      if (typeof value === "string") return [unresolved(s, value)]
      stream = value
    }
    return done(s, stream)
  }
  if (op.name === "subscribe") {
    if (first?.kind !== "observable") return [unresolved(s, "Subscription receiver has no established observable identity")]
    const pending = pendingBounds.get(first)
    if (pending !== undefined && !first.managed) return [unresolved(s, pending)]
    const id = m.nextId++
    const handle = { kind: "resource", id, name: "subscription" } as const
    s.events.push({ kind: "subscription", stream: first, handler: args[1] ?? pathValue(undefined), id })
    s.events.push({ kind: "acquire", target: "subscription", value: handle })
    if (!first.synchronous) {
      s.live.set(id, handle.name)
      s.subscriptions.set(id, first)
      if (first.managed) s.managed.add(id)
    }
    return done(s, handle)
  }
  if (op.name === "unsubscribe" && first?.kind === "resource") {
    releaseSubscription(s, first.id)
    return done(s)
  }
  if (op.name === "add" && first?.kind === "resource" && args[1]?.kind === "resource" && s.composite.has(first.id)) {
    s.composite.set(first.id, new Set([...(s.composite.get(first.id) ?? []), args[1].id]))
    return done(s)
  }
  if ((op.name === "next" || op.name === "complete") && first?.kind === "observable") {
    for (const [id, sub] of s.subscriptions) {
      if ((op.name === "next" && sub.notifier === first.id) || (op.name === "complete" && sub.id === first.id)) releaseSubscription(s, id)
    }
    return done(s)
  }
  if (op.name === "onDestroy" && first?.kind === "destroy-ref" && args[1]?.kind === "closure") {
    s.cleanups.push(args[1])
    return done(s)
  }
  return [unresolved(s, `RxJS operation "${op.name}" has an unresolved receiver or argument`)]
}
