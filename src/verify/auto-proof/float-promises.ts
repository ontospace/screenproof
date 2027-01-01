import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import { applyFunction, type Callable } from "./float-functions"
import { invalidateShared, schedules } from "./float-reentry"
import { opaqueEffects } from "./float-effects"
// The microtask queue is part of the symbolic store. Subscribing to a pending
// promise does not enqueue a job until settlement. Subscribing to a settled
// promise always queues, even when the handler is missing.
import type { ExprHost } from "./float-expr"
import { cloneFlow, OBJECT, UNDEF, value, type CallNode, type ExprFlow, type FloatModel, type FlowState, type Frame, type Value, textValue } from "./float-model"
import { readIndexed } from "./float-array"
import { constOf, literal } from "./float-terms"

type Outcome = { item: Value; rejected: boolean }
type Reaction =
  | { kind: "assimilate"; output: number; handler: Callable; self: Value; call: CallNode }
  | { kind: "resume" }
  | { kind: "forward"; output: number; restore?: Outcome }
  | { kind: "defer"; source: number; output: number; restore?: Outcome }
  | { kind: "handle"; output: number; call: CallNode; ok?: Value; fail?: Value; always?: Value }
  | { kind: "microtask"; handler: Value; call: CallNode }
  | { kind: "aggregate"; group: number; index: number }
type RecordState = Outcome | { pending: Reaction[] }
type Group = { kind: "all" | "race" | "allSettled" | "any"; output: number; answers: Map<number, Outcome>; size: number }
type Job = { op: Reaction; result: Outcome }
export interface Queue {
  readonly sealed: ReadonlySet<number>
  readonly promises: ReadonlyMap<number, RecordState>
  readonly tasks: readonly Job[]
  readonly groups: ReadonlyMap<number, Group>
}
const empty: Queue = { sealed: new Set(), promises: new Map(), tasks: [], groups: new Map() }
const queue = (s: FlowState) => s.jobs ?? empty
const fulfill = (item: Value): Outcome => ({ item, rejected: false })
const reject = (item: Value): Outcome => ({ item, rejected: true })
const schedule = (s: FlowState, op: Reaction, result: Outcome) => {
  const q = queue(s)
  s.jobs = { ...q, tasks: [...q.tasks, { op, result }] }
}
const put = (s: FlowState, id: number, result: RecordState) => {
  const q = queue(s)
  s.jobs = { ...q, promises: new Map(q.promises).set(id, result) }
}
const make = (m: FloatModel, s: FlowState) => {
  const id = m.nextPromise++
  put(s, id, { pending: [] })
  return id
}
const asValue = (id: number) => value({ kind: "promise", id })

const register = (s: FlowState, id: number, op: Reaction) => {
  const record = queue(s).promises.get(id)
  if (!record) {
    s.gaps.add("promise from an unresolved activation")
    return
  }
  if ("pending" in record) put(s, id, { pending: [...record.pending, op] })
  else schedule(s, op, record)
}
const settle = (s: FlowState, id: number, result: Outcome) => {
  const record = queue(s).promises.get(id)
  if (!record || !("pending" in record)) return
  put(s, id, result)
  for (const reaction of record.pending) schedule(s, reaction, result)
}

const thenable = async (s: FlowState, v: Value) => {
  if (v.kind === "opaque") return true
  if (v.kind !== "ref") return false
  const obj = s.heap.get(v.id)
  if (!obj || obj.getters?.has("then") || obj.openFields || obj.computed?.length) return true
  if (obj.fields.has("then")) return ["fn", "opaque", "known-object"].includes(obj.fields.get("then")!.kind)
  return obj.kind === "record" && obj.external && (!obj.type || !!(await obj.type.getProperty("then")))
}

// Awaiting an already evaluated, non-thenable module still yields to
// queued jobs. If a job enqueues more work while the host resolves the
// import, the resulting ordering is outside this single replay schedule.
export const awaitNamespace = async (host: ExprHost, s: FlowState, ns: Value, call: CallNode, frame?: Frame): Promise<ExprFlow[]> => {
  const id = make(host.model, s)
  settle(s, id, fulfill(ns))
  return (await suspend(host, s, asValue(id), call, frame)).map((p) => {
    if (queue(p.state).tasks.length) p.state.gaps.add("nested jobs race the dynamic import continuation")
    return p
  })
}

// Resolving with another native promise adopts its eventual outcome in an
// assimilation job. Resolving with the promise itself rejects with TypeError.
const resolve = async (m: FloatModel, s: FlowState, id: number, item: Value, call: CallNode) => {
  if (item.kind === "promise") {
    if (item.id === id) settle(s, id, reject(OBJECT))
    else schedule(s, { kind: "defer", source: item.id, output: id }, fulfill(UNDEF))
  } else if (await thenable(s, item)) {
    const handler = ownThen(s, item)
    if (handler) {
      schedule(s, { kind: "assimilate", output: id, self: item, handler, call }, fulfill(UNDEF))
      return
    }
    s.gaps.add("thenable resolution requires its then method")
    await m.opaqueEffects(s, "thenable assimilation", [item], false)
  } else settle(s, id, fulfill(item))
}
export const settledPromise = async (m: FloatModel, s: FlowState, item: Value, call: CallNode, rejected = false) => {
  const id = make(m, s)
  if (rejected) settle(s, id, reject(item))
  else await resolve(m, s, id, item, call)
  return asValue(id)
}
const adopt = async (m: FloatModel, s: FlowState, v: Value, call: CallNode) => (v.kind === "promise" ? v.id : await subscribeValue(m, s, v, call))
const subscribeValue = async (m: FloatModel, s: FlowState, v: Value, call: CallNode) => {
  const id = make(m, s)
  await resolve(m, s, id, v, call)
  return id
}

const setGroup = (s: FlowState, g: Group) => {
  const q = queue(s)
  s.jobs = { ...q, groups: new Map(q.groups).set(g.output, g) }
}
const finishGroup = (m: FloatModel, s: FlowState, g: Group) => {
  if (g.kind === "any") {
    settle(s, g.output, reject(OBJECT))
    return
  }
  const fields = new Map<string, Value>()
  for (let i = 0; i < g.size; i++) {
    const a = g.answers.get(i)!
    const datum =
      g.kind !== "allSettled"
        ? a.item
        : m.allocate(s, "record", "settlement", {
            fields: new Map([
              ["status", textValue(a.rejected ? "rejected" : "fulfilled")],
              [a.rejected ? "reason" : "value", a.item],
            ]),
          })
    fields.set(String(i), datum)
  }
  settle(s, g.output, fulfill(m.allocate(s, "array", "promise results", { length: literal(g.size), fields })))
}
const aggregate = (m: FloatModel, s: FlowState, op: Extract<Reaction, { kind: "aggregate" }>, result: Outcome) => {
  const g = queue(s).groups.get(op.group)
  if (!g) return
  if (g.kind === "race" || (g.kind === "all" && result.rejected) || (g.kind === "any" && !result.rejected)) {
    settle(s, g.output, result)
    return
  }
  const next = { ...g, answers: new Map(g.answers).set(op.index, result) }
  setGroup(s, next)
  if (next.answers.size === g.size) finishGroup(m, s, next)
}

export const promiseCall = async (m: FloatModel, s: FlowState, call: CallNode, kind: string, recv: Value | undefined, args: readonly Value[]): Promise<Value | undefined> => {
  const v = args[0] ?? UNDEF
  if (kind === "queueMicrotask") {
    schedule(s, { kind: "microtask", handler: v, call }, fulfill(UNDEF))
    return UNDEF
  }
  if (recv?.kind === "promise") {
    if (kind !== "then" && kind !== "catch" && kind !== "finally") return
    const output = make(m, s)
    const invoke = { kind: "handle", output, call } as const
    register(s, recv.id, kind === "finally" ? { ...invoke, always: v } : kind === "catch" ? { ...invoke, fail: v } : { ...invoke, ok: v, fail: args[1] ?? UNDEF })
    return asValue(output)
  }
  if (kind === "resolve") return v.kind === "promise" ? v : await settledPromise(m, s, v, call)
  if (kind === "reject") return await settledPromise(m, s, v, call, true)
  if (kind === "race" || kind === "all" || kind === "allSettled" || kind === "any") {
    const store = v.kind === "ref" ? s.heap.get(v.id) : undefined
    const n = store?.kind === "array" && store.length ? constOf(store.length) : undefined
    if (typeof n !== "number" || n > 64) return
    const output = make(m, s)
    const group = { kind, output, size: n, answers: new Map<number, Outcome>() } satisfies Group
    setGroup(s, group)
    for (let i = 0; i < n; i++) register(s, await adopt(m, s, await readIndexed(m, s, v, literal(i)), call), { kind: "aggregate", group: output, index: i })
    if (!n && kind !== "race") finishGroup(m, s, group)
    return asValue(output)
  }
  return
}

const processJob = async (host: ExprHost, s: FlowState, task: Job, frame?: Frame): Promise<FlowState[]> => {
  const { model: m } = host
  const { op, result } = task
  if (op.kind === "assimilate") return await executor(host, s, op.call, op.handler, op.output, frame, op.self)
  if (op.kind === "forward") settle(s, op.output, result.rejected ? result : (op.restore ?? result))
  if (op.kind === "defer") register(s, op.source, { ...op, kind: "forward" })
  if (op.kind === "aggregate") aggregate(m, s, op, result)
  if (op.kind === "handle" || op.kind === "microtask") {
    const handler = op.kind === "microtask" ? op.handler : (op.always ?? (result.rejected ? op.fail : op.ok))
    if (handler?.kind === "fn") {
      const args = op.kind === "microtask" || op.always ? [] : [result.item]
      return await mapAsync(await applyFunction(host, handler, op.call, args, s, frame), async ({ state, value: v, thrown }) => {
        if (op.kind === "handle") {
          if (thrown) settle(state, op.output, reject(v))
          else if (op.always) {
            const inner = make(m, state)
            register(state, await adopt(m, state, v, op.call), { kind: "forward", output: inner, restore: result })
            await resolve(m, state, op.output, asValue(inner), op.call)
          } else await resolve(m, state, op.output, v, op.call)
        }
        return state
      })
    }
    if (handler?.kind === "opaque" || handler?.kind === "known-object") {
      s.gaps.add("unresolved microtask handler")
      await m.opaqueEffects(s, "microtask", [handler], false)
    } else if (op.kind === "handle") settle(s, op.output, result)
  }
  return [s]
}

// Stop at the continuation job. Jobs enqueued by earlier handlers can remain
// pending across this await, and run only after the next suspension.
const drain = async (host: ExprHost, s: FlowState, frame?: Frame, detached = false, arbitrary = false): Promise<ExprFlow[]> => {
  const m = host.model
  const todo = [s],
    exits: ExprFlow[] = []
  let steps = 0
  while (todo.length) {
    const current = todo.pop()!
    const q = queue(current)
    const task = q.tasks[0]
    if (!task || ++steps > 256 || m.opts.signal?.aborted) {
      if (task || !detached) current.gaps.add(task ? "microtask exploration budget exhausted" : "unresolved promise settlement")
      exits.push({ state: current, value: m.unknown("pending promise") })
      continue
    }
    current.jobs = { ...q, tasks: q.tasks.slice(1) }
    if (arbitrary) {
      invalidateShared(m, current)
      current.concrete = false
    }
    if (task.op.kind === "resume") {
      exits.push({ state: current, value: task.result.item, ...(task.result.rejected ? { thrown: true as const } : {}) })
    } else todo.push(...(await processJob(host, current, task, frame)))
  }
  return exits
}
export const finishJobs = async (host: ExprHost, s: FlowState) => {
  if (s.jobs?.tasks.length) await drain(host, s, undefined, true, !host.model.replayingInput && !!host.model.sharedBindings.size)
}

export const suspend = async (host: ExprHost, s: FlowState, v: Value, call: CallNode, frame?: Frame): Promise<ExprFlow[]> => {
  const m = host.model
  const local = v.kind === "promise" || !!ownThen(s, v)
  if (local) register(s, await adopt(m, s, v, call), { kind: "resume" })
  else schedule(s, { kind: "resume" }, fulfill(v))
  return await flatMapAsync(
    await flatMapAsync(await schedules(host, s, call, frame, local || !(await thenable(s, v))), async ({ state, arbitrary }) => await drain(host, state, frame, false, arbitrary)),
    async (p) => {
      const st = p.state
      if (!m.replayingInput) await opaqueEffects(m, st, "await", [], true, false, false)
      else if (!local && (await thenable(st, v))) await m.opaqueEffects(st, "external suspension", [], false)
      if (local || !(await thenable(st, v))) return [p]
      const next = m.unknown("suspension value")
      if (st.jobs?.tasks.length) st.gaps.add("external suspension may reorder pending reactions")
      return st.catchDepth
        ? [
            { state: st, value: next },
            { state: cloneFlow(st), value: m.unknown("rejection"), thrown: true as const },
          ]
        : [{ state: st, value: next }]
    }
  )
}

const suspends = new WeakMap<import("./float-model").Fn, boolean>()
export const hasSuspension = (m: FloatModel, fn: import("./float-model").Fn) => {
  const cached = suspends.get(fn)
  if (cached !== undefined) return cached
  const { ts } = m
  const scan = (node: import("../../lang/ts").Node): boolean => {
    if (ts.isFunctionLike(node)) return false
    if (ts.isAwaitExpression(node) || (ts.isForOfStatement(node) && node.awaitModifier)) return true
    return ts.forEachChild(node, scan) === true
  }
  const result = fn.body === undefined || scan(fn.body)
  suspends.set(fn, result)
  return result
}

// A resolving pair shares an AlreadyResolved cell. Seal the cell *before*
// assimilating its argument. A later reject or executor throw must then be
// ignored even when the adopted promise is still pending.
type Settler = Extract<Value, { kind: "settler" }>
export const callSettler = async (m: FloatModel, s: FlowState, call: CallNode, fn: Settler, item: Value) => {
  const q = queue(s)
  if (q.sealed.has(fn.token)) return
  s.jobs = { ...q, sealed: new Set(q.sealed).add(fn.token) }
  if (fn.reject) settle(s, fn.id, reject(item))
  else await resolve(m, s, fn.id, item, call)
}
const executor = async (host: ExprHost, s: FlowState, call: CallNode, fn: Callable, id: number, frame?: Frame, self?: Value) => {
  const m = host.model
  const token = m.nextPromise++
  const ok = value({ kind: "settler", token, id, reject: false })
  const fail = { ...ok, kind: "settler" as const, token, id, reject: true }
  return await mapAsync(await applyFunction(host, fn, call, [ok, fail], s, frame, self), async (p) => {
    if (p.thrown) await callSettler(m, p.state, call, fail, p.value)
    return p.state
  })
}
const ownThen = (s: FlowState, item: Value) => {
  if (item.kind !== "ref") return
  const obj = s.heap.get(item.id)
  if (!obj || obj.openFields || obj.computed?.length || obj.getters?.has("then")) return
  const f = obj.fields.get("then")
  return f?.kind === "fn" ? f : undefined
}

export const newPromise = async (host: ExprHost, s: FlowState, call: CallNode, body: Value, frame?: Frame): Promise<ExprFlow[]> => {
  const m = host.model
  if (body.kind === "opaque" || body.kind === "known-object") {
    s.gaps.add("promise executor is external")
    await m.opaqueEffects(s, "promise executor", [body], false)
    return [{ state: s, value: m.unknown("promise executor result") }]
  }
  if (body.kind !== "fn") return [{ state: s, value: OBJECT, thrown: true }]
  const id = make(m, s)
  return (await executor(host, s, call, body, id, frame)).map((state) => ({ state, value: asValue(id) }))
}
