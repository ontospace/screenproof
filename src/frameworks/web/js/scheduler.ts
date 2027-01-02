import { flatMapAsync } from "../../../lang/ts/async"
import type { Node } from "../../../lang/ts"
import { advanceTurn } from "./lifecycle"
import { intrinsic, isKind, noProperties, num, step, unknown, widen, type Engine, type Frame, type Ref, type State, type Steps, type Value } from "./model"
import { toNumber } from "./operators"

export const newPromise = async (e: Engine, s: State, f: Frame, executor: Value, site: Node): Promise<Steps> => {
  if (!isKind(executor, "function") && !isKind(executor, "intrinsic")) return step(s, { kind: "exception", value: "TypeError: Promise executor is noncallable" })
  const ref = e.model.alloc(s, { kind: "promise", properties: noProperties, pending: true })
  return (await e.invoke(executor, [intrinsic("settle.resolve", ref), intrinsic("settle.reject", ref)], undefined, s, { ...f, awaited: false }, site)).map(({ state, value }) => {
    if (isKind(value, "exception")) settlePromise(e, state, ref, value.value, true)
    return { state, value: ref }
  })
}

export const settlePromise = (e: Engine, s: State, ref: Value, value: Value, reject: boolean): Steps => {
  if (!isKind(ref, "ref")) return step(widen(s, "Promise resolver has an unresolved allocation."), undefined)
  const promise = s.heap.get(ref.id)
  if (promise?.kind !== "promise" || promise.pending !== true) return step(s, undefined)
  const settledAt = e.model.id()
  if (!reject && isKind(value, "ref")) {
    const source = s.heap.get(value.id)
    if (source?.kind === "promise") {
      if (source.pending) return step(widen(s, "Promise adoption across two unresolved settlements needs a reaction graph."), undefined)
      s.heap.set(ref.id, { ...promise, pending: false, settledAt, promise: source.promise })
      return step(s, undefined)
    }
    if (source?.properties.has("then")) return step(widen(s, "Promise settlement invokes an opaque thenable."), undefined)
  }
  if (reject) s.heap.set(ref.id, { ...promise, pending: false, settledAt, promise: { kind: "exception", value } })
  else s.heap.set(ref.id, { ...promise, pending: false, settledAt, promise: value })
  s.trace.push(`settle promise ${ref.id}`)
  return step(s, undefined)
}

export const enqueue = (e: Engine, s: State, name: string, args: readonly Value[], site: Node): Steps => {
  const callback = args[0]
  if (name === "clearTimeout") {
    const id = toNumber(e.model, s, callback)?.literal
    if (id === undefined) return step(widen(s, "The cancelled timer identity is unresolved."), undefined)
    const index = s.jobs.findIndex((job) => !job.microtask && job.order === id)
    if (index >= 0) s.jobs.splice(index, 1)
    return step(s, undefined)
  }
  if (!isKind(callback, "function") && !isKind(callback, "intrinsic")) return step(widen(s, "A host job callback is unresolved."), unknown("Host job cannot be lowered."))
  const microtask = name === "queueMicrotask"
  const delay = microtask || args[1] === undefined ? 0 : toNumber(e.model, s, args[1])?.literal
  if (delay === undefined || !Number.isSafeInteger(delay) || delay > 0x7fffffff)
    return step(widen(s, "The timer delay is outside the projected integer scheduler."), unknown("Unknown timer delay."))
  const order = e.model.id()
  s.jobs.push({ callback, args: microtask ? [] : args.slice(2), site, order, due: s.clock + Math.max(0, delay), microtask })
  s.trace.push(`queue ${microtask ? "microtask" : "timer"} ${order}`)
  return step(s, microtask ? undefined : num(order))
}

const microstep = (s: State): State => ({ ...s, trace: [...s.trace, "resume in microtask checkpoint"] })
const runJobs = async (e: Engine, s: State, f: Frame, ref: Ref | undefined, result: Value, barrier: number | undefined, count = 0): Promise<Steps> => {
  if (count >= 32) return step(widen(s, "Awaiting the value exceeded 32 local host jobs."), unknown("Job exploration incomplete."))
  const promise = ref === undefined ? undefined : s.heap.get(ref.id)
  // Already queued microtasks run before the await continuation. If the
  // promise is pending, a host task can settle it after ClearKeptObjects.
  const continuation = barrier ?? (promise?.pending === true ? undefined : promise?.settledAt)
  const job = s.jobs
    .filter((item) => (item.microtask && (continuation === undefined || item.order < continuation)) || promise?.pending === true)
    .toSorted((a, b) => Number(b.microtask) - Number(a.microtask) || a.due - b.due || a.order - b.order)[0]
  if (job === undefined)
    return promise?.pending === true
      ? step(widen(s, "Promise settlement depends on a host event outside the projected job queue."), unknown("Await continuation is unresolved."))
      : step(microstep(s), promise?.kind === "promise" ? promise.promise : result)
  const prepared = job.microtask ? { ...s, trace: [...s.trace, `run microtask ${job.order}`] } : { ...advanceTurn(s), clock: Math.max(s.clock, job.due) }
  const index = prepared.jobs.indexOf(job)
  if (index >= 0) prepared.jobs.splice(index, 1)
  return await flatMapAsync(await e.invoke(job.callback, job.args, undefined, prepared, { ...f, awaited: false }, job.site), async ({ state, value }) => {
    const next = isKind(value, "exception") ? widen(state, "A queued job threw through the host.") : state
    return await runJobs(e, next, f, ref, result, continuation, count + 1)
  })
}

export const awaitProjected = async (e: Engine, v: Value, s: State, f: Frame): Promise<Steps> => {
  if (isKind(v, "ref")) {
    const object = s.heap.get(v.id)
    if (object?.kind === "promise") return await runJobs(e, s, f, v, undefined, object.pending ? undefined : e.model.id())
    if (object?.properties.has("then")) return step(widen(s, "Awaiting a user-defined thenable can run unmodeled effects."), unknown("Thenable result is unresolved."))
  }
  if (isKind(v, "unknown")) return step(widen(s, "Awaiting an unresolved value can run external effects."), v)
  return await runJobs(e, s, f, undefined, v, e.model.id())
}
