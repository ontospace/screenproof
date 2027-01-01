import type { Node } from "typescript"
import { Boundary, type Decisions } from "./model"
import { BrowserPromise, JavaScriptThrow, type BrowserContext, type Evaluation, type Value } from "./values"

interface Job {
  readonly id: number
  readonly queue: string
  readonly due: number
  readonly label: string
  readonly context: BrowserContext
  readonly run: () => void
}

export class Scheduler {
  now = 0
  context: BrowserContext = {}
  readonly trace: { time: number; queue: string; job: string }[] = []
  private readonly micros: Job[] = []
  private readonly jobs: Job[] = []
  private readonly idleJobs: (() => Job)[] = []
  private id = 0
  private steps = 0

  constructor(
    readonly decisions: Decisions,
    readonly cap: number,
    readonly signal: AbortSignal | undefined
  ) {}

  private job(queue: string, delay: number, label: string, run: () => void, context: BrowserContext): Job {
    return { id: ++this.id, queue, due: this.now + delay, label, context, run }
  }

  task(queue: string, delay: number, label: string, run: () => void, context = this.context): number {
    const job = this.job(queue, delay, label, run, context)
    this.jobs.push(job)
    return job.id
  }

  microtask(label: string, run: () => void, context = this.context): void {
    this.micros.push(this.job("microtask", 0, label, run, context))
  }

  onIdle(label: string, run: () => void, context: BrowserContext = {}): void {
    this.idleJobs.push(() => this.job("user", 0, label, run, context))
  }

  cancel(id: number): void {
    const index = this.jobs.findIndex((job) => job.id === id && (job.queue === "timer" || job.queue === "frame"))
    if (index >= 0) this.jobs.splice(index, 1)
  }

  within<T>(context: BrowserContext, run: () => T): T {
    const previous = this.context
    this.context = context
    try {
      return run()
    } finally {
      this.context = previous
    }
  }

  drain(): void {
    while (this.micros.length !== 0 || this.jobs.length !== 0 || this.idleJobs.length !== 0) {
      if (this.signal?.aborted) throw new Boundary("Browser schedule verification was cancelled.")
      if (++this.steps > this.cap) throw new Boundary(`The browser schedule exceeded ${this.cap} jobs.`)
      const micro = this.micros.shift()
      if (micro !== undefined) {
        this.run(micro)
        continue
      }
      if (this.jobs.length === 0) {
        this.run(this.idleJobs.shift()!())
        continue
      }
      this.now = Math.max(this.now, Math.min(...this.jobs.map((job) => job.due)))
      const queues = new Set<string>()
      const ready = this.jobs
        .filter((job) => job.due <= this.now)
        .sort((a, b) => a.due - b.due || a.id - b.id)
        .filter((job) => {
          if (queues.has(job.queue)) return false
          queues.add(job.queue)
          return true
        })
      const job = ready[this.decisions.select(ready.length, "ready browser task source")]!
      this.jobs.splice(this.jobs.indexOf(job), 1)
      this.run(job)
    }
  }

  private run(job: Job): void {
    this.trace.push({ time: this.now, queue: job.queue, job: job.label })
    this.within(job.context, () => {
      try {
        job.run()
      } catch (error) {
        // Browser event-loop exceptions end the current job, without erasing
        // its effects or suppressing later jobs.
        if (!(error instanceof JavaScriptThrow)) throw error
      }
    })
  }

  wait(promise: BrowserPromise, label: string, run: () => void): void {
    const context = this.context
    const enqueue = (): void => this.microtask(label, run, context)
    if (promise.state === "pending") promise.waiters.push(enqueue)
    else enqueue()
  }

  settle(target: BrowserPromise, value: Value, rejected = false): void {
    if (target.state !== "pending") return
    if (!rejected && value instanceof BrowserPromise) {
      if (value === target) {
        this.settle(target, undefined, true)
        return
      }
      this.wait(value, "adopt promise", () => this.settle(target, value.value, value.state === "rejected"))
      return
    }
    if (!rejected && value !== null && typeof value === "object" && "fields" in value && value.fields.has("then"))
      throw new Boundary("A user-defined thenable needs promise assimilation.")
    target.state = rejected ? "rejected" : "fulfilled"
    target.value = value
    for (const waiter of target.waiters.splice(0)) waiter()
  }

  fulfilled(value: Value): BrowserPromise {
    if (value instanceof BrowserPromise) return value
    const promise = new BrowserPromise()
    this.settle(promise, value)
    return promise
  }

  start(evaluation: Evaluation, result = new BrowserPromise()): BrowserPromise {
    const resume = (fulfilled: boolean, value: Value): void => {
      try {
        const next = fulfilled ? evaluation.next(value) : evaluation.throw(new JavaScriptThrow(value))
        if (next.done) {
          this.settle(result, next.value)
          return
        }
        const { promise, node } = next.value
        this.wait(promise, `await line ${node.getSourceFile().getLineAndCharacterOfPosition(node.getStart()).line + 1}`, () => resume(promise.state === "fulfilled", promise.value))
      } catch (error) {
        if (!(error instanceof JavaScriptThrow)) throw error
        this.settle(result, error.value, true)
      }
    }
    resume(true, undefined)
    return result
  }

  synchronous<T>(evaluation: Evaluation<T>, node: Node): T {
    const next = evaluation.next()
    if (!next.done) throw new Boundary("This synchronous operation unexpectedly suspended.", node)
    return next.value
  }
}
