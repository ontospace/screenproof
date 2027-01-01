import type { Node } from "../../../lang/ts"
import { fingerprint } from "./fingerprint"
import { rankNextTick } from "./loop-ranking"
import { TICK, RuntimeThrow, constructor, isRef, keyOf, seq, type Code, type Phase, type Ref, type Task, type Turn, type Value } from "./model"
import { describe, type Interpreter, type Runtime } from "./runtime"

export const newPromise = (r: Runtime): Ref => r.alloc("promise", { promise: { status: "pending", result: undefined, observed: false, adopting: false, reactions: [] } })

const fulfill = (entry: import("./model").PromiseState, status: "resolved" | "rejected", result: Value): void => {
  entry.status = status
  entry.result = result
  for (const reaction of entry.reactions.splice(0)) reaction(entry)
}

export const settle = (r: Runtime, promise: Ref, status: "resolved" | "rejected", result: Value): void => {
  const entry = r.object(promise).promise!
  if (entry.status !== "pending" || entry.adopting) return
  if (status === "resolved" && isRef(result)) {
    const awaited = r.object(result).promise
    if (awaited !== undefined) {
      if (promise.id === result.id) {
        settle(r, promise, "rejected", r.error("Chaining cycle detected for promise"))
        return
      }
      entry.adopting = true
      awaited.observed = true
      if (awaited.status === "pending") awaited.reactions.push((done) => fulfill(entry, done.status === "resolved" ? "resolved" : "rejected", done.result))
      else fulfill(entry, awaited.status, awaited.result)
      return
    }
  }
  fulfill(entry, status, result)
}

export const asPromise = (r: Runtime, value: Value): Ref => {
  if (isRef(value)) {
    const entry = r.object(value)
    if (entry.promise !== undefined) return value
  }
  const promise = newPromise(r)
  settle(r, promise, "resolved", value)
  return promise
}

/** Advance an independent async continuation until completion or the next await.
 * The lexical generator is never cloned; schedule alternatives replay from entry. */
const advance = async (vm: Interpreter, code: Code<Value>, promise: Ref | undefined, into?: { readonly rejected: boolean; readonly value: Value }): Promise<Value> => {
  const r = vm.runtime
  try {
    const result = into?.rejected ? await code.throw(new RuntimeThrow(into.value)) : await code.next(into?.value)
    if (result.done) {
      if (promise !== undefined) settle(r, promise, "resolved", result.value)
      return result.value
    }
    const { promise: awaited, node } = result.value
    const state = r.object(awaited).promise!
    state.observed = true
    const stores = r.stores
    const intended = r.intended
    const request = r.request
    const resume = r.internal("await continuation", [awaited, promise], async (args) => await advance(vm, code, promise, { rejected: args[0] === true, value: args[1] }))
    const enqueue = (after: typeof state): void => {
      const previous = r.request
      r.request = request
      r.enqueue("Microtask", resume, [after.status === "rejected", after.result], node, 0, stores, intended)
      r.request = previous
    }
    if (state.status === "pending") state.reactions.push(enqueue)
    else enqueue(state)
    r.record(node, "await", { promise: awaited.id, status: state.status })
    return undefined
  } catch (error) {
    if (!(error instanceof RuntimeThrow) || promise === undefined) throw error
    settle(r, promise, "rejected", error.value)
    return undefined
  }
}

export const startAsync = async (vm: Interpreter, code: Code<Value>): Promise<Ref> => {
  const promise = newPromise(vm.runtime)
  await advance(vm, code, promise)
  return promise
}

export const runCode = async (vm: Interpreter, code: Code<Value>): Promise<Value> => await advance(vm, code, undefined)

export interface QueueResult {
  readonly idle: boolean
  readonly complete: boolean
}

interface PhaseBatch {
  readonly phase: "Check" | "Timers"
  readonly remaining: Set<number>
}

const selectPhase = (r: Runtime, microtasks: boolean, batch: PhaseBatch | undefined): Phase | undefined => {
  const has = (phase: Phase): boolean => r.tasks.some((task) => task.phase === phase)
  if (microtasks && has("Microtask")) return "Microtask"
  if (has("NextTick")) return "NextTick"
  if (has("Microtask")) return "Microtask"
  if (batch !== undefined && r.tasks.some((task) => batch.remaining.has(task.id))) return batch.phase
  const check = has("Check")
  const poll = has("Poll")
  const firstTimer = r.tasks.filter((task) => task.phase === "Timers").reduce((delay, task) => Math.min(delay, task.delay), Infinity)
  const available: Phase[] = []
  if (r.thisPhase === "Poll") {
    if (poll) available.push("Poll")
    if (check) available.push("Check")
    else if (firstTimer !== Infinity) available.push("Timers")
  } else if (r.thisPhase === "Check" && (poll || firstTimer !== Infinity)) {
    if (poll) available.push("Poll")
    if (firstTimer !== Infinity) available.push("Timers")
  } else {
    if (poll) available.push("Poll")
    if (check) available.push("Check")
    if (firstTimer !== Infinity) available.push("Timers")
  }
  if (available.length === 0) return undefined
  const phase = available[r.choose("ready libuv phase after " + r.thisPhase, available.length)]!
  if (phase === "Timers") r.now = Math.max(r.now, firstTimer)
  return phase
}

const selectTask = (r: Runtime, phase: Phase, batch: PhaseBatch | undefined): Task => {
  const tasks = r.tasks.filter((task) => task.phase === phase && (batch?.phase !== phase || batch.remaining.has(task.id)))
  if (phase === "Timers") return tasks.reduce((first, task) => (task.delay < first.delay ? task : first))
  if (phase === "Poll") return tasks[r.choose("poll completion", tasks.length)]!
  return tasks[0]!
}

const describeTurn = (turn: Turn): string => constructor("Turn", turn.phase, turn.before, turn.after, turn.pendingTicks, "{" + turn.waiting.join(",") + "}", turn.running)

const tickRegistration = (task: Task): boolean => task.phase === "NextTick" && !(task.callback.kind === "internal" && task.callback.name.startsWith("internal "))

interface TickEpisode {
  readonly checkpoint: number
  readonly seen: Map<number, number>
  readonly origins: Map<string, Node>
  readonly turns: Turn[]
}

const finishTicks = (r: Runtime, episode: TickEpisode, endpoint: Turn, cycleStart?: number): void => {
  const { checkpoint, turns } = episode
  const cycle = cycleStart === undefined ? undefined : turns.slice(cycleStart)
  const checked = cycle === undefined ? [...turns, endpoint] : turns
  const certificate =
    cycle === undefined
      ? constructor("QueueProgress", seq(checked.map(describeTurn)), turns.length, checkpoint)
      : "!TickCycle(" + seq(cycle.map(describeTurn)) + "," + checkpoint + ")"
  for (const node of episode.origins.values())
    r.observe(
      TICK,
      node,
      "next-tick queue progress",
      "This next-tick path permits the event loop to reach a host phase boundary.",
      "A recurring next-tick state prevents the event loop from reaching pending poll, timer, or check work.",
      certificate,
      { checkpoint, turns: checked, ...(cycle === undefined ? {} : { cycle }), model: "Node task phases; exact live-state equality" }
    )
}

export const drain = async (vm: Interpreter, anchor: Node, esm: boolean, moduleInitialization?: Ref): Promise<QueueResult> => {
  const r = vm.runtime
  let microtasks = esm
  let batch: PhaseBatch | undefined
  let episode: TickEpisode | undefined
  const stateIds = new Map<string, number>()
  const stateId = (): number => {
    const sig = fingerprint(r, microtasks)
    const old = stateIds.get(sig)
    if (old !== undefined) return old
    const id = stateIds.size + 1
    stateIds.set(sig, id)
    return id
  }

  for (let i = 0; ; i++) {
    r.step(anchor)
    if (moduleInitialization !== undefined && r.object(moduleInitialization).promise?.status === "rejected") return { idle: false, complete: true }
    for (let j = r.tasks.length - 1; j >= 0; j--) if (r.cancelledTasks.has(r.tasks[j]!.id)) r.tasks.splice(j, 1)
    const phase = selectPhase(r, microtasks, batch)
    const host = phase === "Timers" || phase === "Check" || phase === "Poll"
    if (host || phase === undefined) {
      const rejected = [...r.heap.values()].find(({ promise }) => promise?.status === "rejected" && !promise.observed)?.promise
      if (rejected !== undefined) {
        if (isRef(rejected.result)) r.escapedErrors.add(rejected.result.id)
        r.record(anchor, "unhandled promise rejection", { error: describe(rejected.result) })
        if (episode !== undefined) r.issue(anchor, "An unhandled rejection stopped before the next-tick progress checkpoint.")
        return { idle: false, complete: true }
      }
    }
    if (episode !== undefined && (host || phase === undefined)) {
      // A checkpoint observes entry to the host turn. It takes no slot in
      // any native queue and therefore cannot change the executable schedule.
      const boundary = stateId()
      finishTicks(r, episode, { phase: phase ?? "Poll", before: boundary, after: boundary, pendingTicks: 0, waiting: [episode.checkpoint], running: episode.checkpoint })
      episode = undefined
    }
    if (phase === undefined) return { idle: r.tasks.length === 0, complete: true }
    if (i === r.limits.turns) {
      if (phase === "NextTick" && episode !== undefined) {
        const repeated = episode.seen.get(stateId())
        if (repeated !== undefined) {
          finishTicks(r, episode, episode.turns.at(-1)!, repeated)
          return { idle: false, complete: true }
        }
      }
      const task = phase === "NextTick" ? selectTask(r, phase, batch) : undefined
      if (task !== undefined && episode !== undefined && (await rankNextTick(r, task, [...episode.origins.values()]))) {
        for (const rule of r.enabled) if (rule !== TICK) r.issueRule(rule, anchor, "The next-tick ranking does not run the remaining host effects.")
      } else r.issue(anchor, "The Node queue did not drain within the task bound and no exact next-tick state recurred.")
      return { idle: false, complete: false }
    }
    if (batch !== undefined && !r.tasks.some((task) => batch!.remaining.has(task.id))) batch = undefined
    if ((phase === "Check" || phase === "Timers") && batch === undefined) {
      batch = { phase, remaining: new Set(r.tasks.filter((task) => task.phase === phase && (phase !== "Timers" || task.delay <= r.now)).map((task) => task.id)) }
    }
    const task = selectTask(r, phase, batch)
    if (r.enabled.has(TICK) && episode === undefined && tickRegistration(task)) {
      episode = { checkpoint: r.id(), seen: new Map(), origins: new Map(), turns: [] }
    }
    const before = episode === undefined ? 0 : stateId()
    if (episode !== undefined) {
      if (phase === "NextTick") {
        const old = episode.seen.get(before)
        if (old !== undefined) {
          finishTicks(r, episode, episode.turns.at(-1)!, old)
          return { idle: false, complete: true }
        }
        episode.seen.set(before, episode.turns.length)
      } else episode.seen.clear()
      if (tickRegistration(task)) episode.origins.set(keyOf(task.site), task.site)
    }
    const waiting =
      episode === undefined
        ? []
        : [episode.checkpoint, ...r.tasks.filter((queued) => queued.phase === "Poll" || queued.phase === "Check" || queued.phase === "Timers").map((queued) => queued.id)]
    const pendingTicks = r.tasks.filter((queued) => queued.phase === "NextTick").length
    r.tasks.splice(r.tasks.indexOf(task), 1)
    batch?.remaining.delete(task.id)
    microtasks = phase === "Microtask"
    const priorPhase = r.thisPhase
    const priorStores = r.stores
    const priorIntended = r.intended
    const priorRequest = r.request
    r.stores = task.stores
    r.intended = task.intended
    r.request = task.request
    r.thisPhase = phase
    r.record(task.site, "run", { phase, task: task.id, request: task.request })
    try {
      await runCode(vm, vm.invoke(task.callback, task.args, undefined, task.site))
    } catch (error) {
      if (!(error instanceof RuntimeThrow)) throw error
      const value = error.value
      if (isRef(value)) r.escapedErrors.add(value.id)
      r.record(task.site, "uncaught callback error", { error: describe(value) })
      if (episode !== undefined) r.issue(anchor, "An uncaught callback stopped before the next-tick progress checkpoint.")
      return { idle: false, complete: true }
    } finally {
      r.stores = priorStores
      r.intended = priorIntended
      r.request = priorRequest
      if (!host) r.thisPhase = priorPhase
    }
    if (episode !== undefined) {
      const after = stateId()
      episode.turns.push({ phase, before, after, waiting, pendingTicks, running: task.id })
    }
  }
}
