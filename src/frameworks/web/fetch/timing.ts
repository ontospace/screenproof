import { delay, exactBoundValue, intersectAll, sampleZone, zeroZone, type Difference } from "../../../check/timing/exact-zone"
import { Boundary, type Decisions } from "../nav/model"
import { Scheduler } from "../nav/schedule"
import { JavaScriptThrow, type BrowserContext } from "../nav/values"

interface Job {
  readonly id: number
  readonly queue: string
  readonly label: string
  readonly lower: number
  readonly upper: number
  readonly requested: number
  readonly context: BrowserContext
  readonly run: () => Promise<unknown>
  readonly timerNest: number
}

interface Event {
  readonly job: string
  readonly time: number
  readonly window: readonly number[]
  readonly feasibleAt: string
  readonly readyBy: number
  readonly queue: string
}

const atMost = (bound: number): Difference => ({ i: 1, j: 0, value: exactBoundValue(bound), strict: false })
const atLeast = (bound: number): Difference => ({ i: 0, j: 1, value: -exactBoundValue(bound), strict: false })

/** A bounded integer-time browser queue. Only runnable timer orders with a
 * non-empty exact difference-bound zone are exposed to source exploration. */
export class FetchSchedule extends Scheduler {
  readonly timing: Event[] = []
  private readonly microtasks: Job[] = []
  private readonly tasks: Job[] = []
  private readonly idle: Job[] = []
  private serial = 0
  private fuel: number
  private timerNest = 0

  constructor(
    decisions: Decisions,
    cap: number,
    signal: AbortSignal | undefined,
    readonly slack: number
  ) {
    super(decisions, cap, signal)
    this.fuel = cap
  }

  override task(queue: string, after: number, label: string, run: () => Promise<unknown>, context = this.context): number {
    const isTimer = queue === "timer"
    const nominal = isTimer && this.timerNest > 5 ? Math.max(after, 4) : after
    if (!Number.isSafeInteger(nominal) || nominal < 0 || !Number.isSafeInteger(this.now + nominal + this.slack))
      throw new Boundary("The scheduler cannot represent this delay as an exact safe integer.")
    const lower = this.now + nominal
    const variation = isTimer || queue === "abort-timeout" ? this.slack : 0
    const id = ++this.serial
    this.tasks.push({ id, queue, label, run, context, lower, upper: lower + variation, requested: nominal, timerNest: isTimer ? this.timerNest + 1 : 0 })
    return id
  }

  override microtask(label: string, run: () => Promise<unknown>, context = this.context): void {
    this.microtasks.push({ id: ++this.serial, queue: "microtask", label, run, context, lower: this.now, upper: this.now, requested: 0, timerNest: 0 })
  }

  override onIdle(label: string, run: () => Promise<unknown>, context: BrowserContext = {}): void {
    this.idle.push({ id: ++this.serial, queue: "idle", label, run, context, lower: this.now, upper: this.now, requested: 0, timerNest: 0 })
  }

  override cancel(id: number): void {
    const index = this.tasks.findIndex((task) => task.id === id && task.queue === "timer")
    if (index >= 0) this.tasks.splice(index, 1)
  }

  override async drain(): Promise<void> {
    while (this.tasks.length > 0 || this.microtasks.length > 0 || this.idle.length > 0) {
      if (this.signal?.aborted) throw new Boundary("Fetch schedule verification was cancelled.")
      if (--this.fuel < 0) throw new Boundary("The job exploration reached its instruction budget.")
      const ready = this.microtasks.shift()
      if (ready !== undefined) {
        await this.dispatch(ready)
        continue
      }
      if (this.tasks.length === 0) {
        await this.dispatch(this.idle.shift()!)
        continue
      }
      await this.advance()
    }
  }

  private async advance(): Promise<void> {
    const readyBy = Math.min(...this.tasks.map((job) => job.upper))
    const feasible: { job: Job; time: number; valuation: string }[] = []
    for (const job of this.tasks) {
      const blocked = this.tasks.some(
        (prior) => prior.id < job.id && prior.queue === job.queue && (job.queue === "timer" || job.queue === "abort-timeout") && prior.requested <= job.requested
      )
      if (blocked) continue
      const region = intersectAll(delay(zeroZone(2)), [atLeast(this.now), atLeast(job.lower), atMost(job.upper), atMost(readyBy)])
      if (region === undefined) continue
      for (let time = Math.max(this.now, job.lower); time <= Math.min(job.upper, readyBy); time += 1) {
        const tick = intersectAll(region, [atLeast(time), atMost(time)])
        if (tick !== undefined) feasible.push({ job, time, valuation: sampleZone(tick)[0]! })
      }
    }
    if (feasible.length === 0) throw new Boundary("No clock valuation can dispatch the remaining browser jobs.")
    const { job, time, valuation } = feasible[this.decisions.select(feasible.length, "DBM-feasible browser task and dispatch time")]!
    this.tasks.splice(this.tasks.indexOf(job), 1)
    this.now = time
    this.timing.push({ job: job.label, time, feasibleAt: valuation, window: [job.lower, job.upper], readyBy, queue: job.queue })
    await this.dispatch(job)
  }

  private async dispatch(job: Job): Promise<void> {
    this.trace.push({ time: this.now, queue: job.queue, job: job.label })
    const previous = this.timerNest
    this.timerNest = job.timerNest
    try {
      await this.within(job.context, job.run)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
    } finally {
      this.timerNest = previous
    }
  }
}

export const timerDelay = (input: number): number => Math.max(0, input | 0)
