import { performance } from "node:perf_hooks"
import type { Node } from "../../../lang/ts"
import { locationOf, siteOf } from "./model"
import { Future, ScriptThrow, undef, type Completion, type Realm, type Run, type Value } from "./values"

export type Clock = ReadonlyMap<number, number>

export interface TraceStep {
  readonly agent: number
  readonly label: string
  readonly turn: number
  readonly detail?: Readonly<Record<string, unknown>>
}

type JobStart = () => Run<void> | void
interface Job {
  readonly realm: Realm
  readonly label: string
  readonly source: string
  readonly run: JobStart
  readonly ready?: () => boolean
  readonly clock?: Clock
  generator?: Run<void>
  blocked?: Future
  settled?: Completion
}

interface Agent {
  readonly id: number
  readonly clock: Map<number, number>
  readonly tasks: Job[]
  readonly microtasks: Job[]
  current?: Job
  turn?: number
  nextEvent: number
}

export class Choice extends Error {
  constructor(readonly count: number) {
    super("A legal schedule choice needs exploration.")
  }
}

export class Bound extends Error {}

export class Scheduler {
  readonly trace: TraceStep[] = []
  readonly uncaught: { readonly error: ScriptThrow; readonly realm: Realm }[] = []
  readonly agents = new Map<number, Agent>()
  private nextTurn = 1
  private nextAgent = 1
  private choicesUsed = 0
  private fuel = 3000
  private currentAgent?: Agent
  private currentJob?: Job
  private checkpoint: (agent: number, turn: number) => void = () => {}

  constructor(
    readonly choices: readonly number[],
    readonly signal?: AbortSignal,
    readonly deadline?: number
  ) {}

  addAgent(): number {
    const id = this.nextAgent++
    this.agents.set(id, { id, clock: new Map(), tasks: [], microtasks: [], nextEvent: 0 })
    return id
  }

  get agent(): number {
    return this.currentAgent?.id ?? 0
  }

  get turn(): number {
    return this.currentAgent?.turn ?? 0
  }

  get realm(): Realm {
    if (this.currentJob === undefined) throw new Error("No JavaScript job is executing.")
    return this.currentJob.realm
  }

  onCheckpoint(callback: (agent: number, turn: number) => void): void {
    this.checkpoint = callback
  }

  tick(): void {
    if (--this.fuel <= 0) throw new Bound("Browser execution reached the 3,000-operation bound.")
    if (this.signal?.aborted) throw new Bound("Browser schedule exploration was cancelled.")
    if (this.deadline !== undefined && performance.now() >= this.deadline) throw new Bound("Browser schedule exploration timed out.")
  }

  pick<T>(choices: readonly T[]): T {
    if (choices.length === 1) return choices[0]!
    const selected = this.choices[this.choicesUsed++]
    if (selected === undefined) throw new Choice(choices.length)
    if (selected < 0 || selected >= choices.length) throw new Bound("A schedule replay diverged.")
    return choices[selected]!
  }

  note(label: string, node?: Node, detail?: Readonly<Record<string, unknown>>): void {
    this.trace.push({ agent: this.agent, label, turn: this.turn, detail: node === undefined ? detail : { location: locationOf(siteOf(node)), ...detail } })
  }

  stamp(): Clock {
    const agent = this.currentAgent
    if (agent === undefined) throw new Error("An event needs a current agent.")
    agent.clock.set(agent.id, ++agent.nextEvent)
    return new Map(agent.clock)
  }

  merge(clock: Clock | undefined): void {
    if (clock === undefined) return
    const target = this.currentAgent?.clock
    if (target === undefined) throw new Error("Synchronization needs a current agent.")
    for (const [agent, position] of clock) target.set(agent, Math.max(position, target.get(agent) ?? 0))
  }

  task(realm: Realm, label: string, source: string, run: JobStart, options?: { readonly ready?: () => boolean; readonly clock?: Clock }): void {
    this.agents.get(realm.agent)!.tasks.push({ realm, label, source, run, ...options })
  }

  microtask(realm: Realm, label: string, run: JobStart): void {
    this.agents.get(realm.agent)!.microtasks.push({ realm, label, source: "microtask", run })
  }

  observe(promise: Future, callback: (completion: Completion) => void): void {
    if (promise.completion !== undefined) callback(promise.completion)
    else promise.reactions.push(callback)
  }

  settle(future: Future, completion: Completion): void {
    if (future.completion !== undefined) return
    future.completion = completion
    future.dependencies = []
    for (const reaction of future.reactions.splice(0)) reaction(completion)
  }

  resolve(future: Future, value: Value): void {
    if (value === future) {
      this.settle(future, { ok: false, error: new ScriptThrow(undefined, "TypeError", "A promise cannot resolve to itself") })
    } else if (value instanceof Future) {
      future.dependencies = [value]
      this.observe(value, (completion) => this.settle(future, completion))
    } else this.settle(future, { ok: true, value })
  }

  private finishTurn(agent: Agent): void {
    if (agent.turn !== undefined && agent.microtasks.length === 0) {
      const turn = agent.turn
      delete agent.turn
      this.checkpoint(agent.id, turn)
    }
  }

  private start(agent: Agent, job: Job, isMicrotask: boolean): void {
    if (!isMicrotask || agent.turn === undefined) agent.turn = this.nextTurn++
    const queue = isMicrotask ? agent.microtasks : agent.tasks
    queue.splice(queue.indexOf(job), 1)
    agent.current = job
    job.generator = runJob(job.run)
  }

  private async slice(agent: Agent, job: Job): Promise<void> {
    this.currentAgent = agent
    this.currentJob = job
    const generator = job.generator!
    try {
      const settled = job.settled
      delete job.blocked
      delete job.settled
      const next = settled?.ok === false ? await generator.throw(settled.error) : await generator.next(settled?.value ?? undef)
      if (next.done) {
        delete agent.current
        this.finishTurn(agent)
      } else if (next.value.kind === "wait") {
        const wait = next.value.future
        this.observe(wait, (completion) => {
          const resume: JobStart = async function* () {
            yield* continueRun(generator, completion)
          }
          this.microtask(job.realm, "Resume async job", resume)
        })
        delete agent.current
        this.finishTurn(agent)
      } else if (next.value.kind === "block") {
        job.blocked = next.value.future
        this.observe(job.blocked, (completion) => {
          job.settled = completion
        })
      }
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      this.uncaught.push({ error, realm: job.realm })
      this.note("Uncaught JavaScript exception", undefined, { name: error.name })
      delete agent.current
      this.finishTurn(agent)
    } finally {
      this.currentAgent = undefined
      this.currentJob = undefined
    }
  }

  private candidates(): { agent: Agent; job: Job; microtask: boolean; start: boolean }[] {
    const options: { agent: Agent; job: Job; microtask: boolean; start: boolean }[] = []
    for (const agent of this.agents.values()) {
      if (agent.current !== undefined) {
        if (agent.current.blocked === undefined || agent.current.settled !== undefined) options.push({ agent, job: agent.current, microtask: false, start: false })
        continue
      }
      const micro = agent.microtasks[0]
      if (micro !== undefined) {
        options.push({ agent, job: micro, microtask: true, start: true })
        continue
      }
      const seen = new Set<string>()
      for (const job of agent.tasks) {
        if (seen.has(job.source)) continue
        seen.add(job.source)
        if (job.ready?.() !== false) options.push({ agent, job, microtask: false, start: true })
      }
    }
    return options
  }

  async drain(): Promise<void> {
    for (let index = 0; index < 180; index += 1) {
      this.tick()
      const pending = this.candidates()
      if (pending.length === 0) return
      const { agent, job, microtask, start } = this.pick(pending)
      if (start) {
        this.start(agent, job, microtask)
        this.currentAgent = agent
        this.merge(job.clock)
        this.note(job.label)
        this.currentAgent = undefined
      }
      await this.slice(agent, job)
    }
    throw new Bound("Browser scheduling reached the 180-step bound.")
  }
}

const runJob = async function* (start: JobStart): Run<void> {
  const result = start()
  if (result !== undefined) yield* result
}

export const continueRun = async function* <T>(run: Run<T>, completion: Completion): Run<T> {
  let response = completion
  let result: IteratorResult<import("./values").Effect, T>
  while (true) {
    result = response.ok ? await run.next(response.value) : await run.throw(response.error)
    if (result.done) break
    try {
      response = { ok: true, value: yield result.value }
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      response = { ok: false, error }
    }
  }
  return result.value
}
