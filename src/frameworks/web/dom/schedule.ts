import { performance } from "node:perf_hooks"
import type { CssSite } from "../../../extract/css/syntax"
import { delay, hasUnboundedDelay, intersectAll, sampleZone, zeroZone, oneTimeUnit, type ExactZone } from "../../../check/timing/exact-zone"
import type { Rational } from "../../../check/layout/rational"
import { Unsupported, eventParents, label, type DomSnapshot, type DomSite } from "./model"
import type { DomTree } from "./tree"
import type { DomStyles } from "./styles"
import type { DomEvents } from "./events"
import { motionEvents, type MotionEvent } from "./motion"
import { DomEvent, JsError, Native, PendingPromise, type Context, type Value } from "./values"

// Integer nanoseconds exclude double-rounding about the zero-time boundary.
// Sub-nanosecond values are outside the browser timing profile.
const ticksPerMillisecond = 1_000_000n
const ticks = ([n, d]: Rational, site: CssSite): bigint => {
  const scaled = n * ticksPerMillisecond
  if (scaled % d !== 0n) throw new Unsupported(site, "A CSS event time lies below the nanosecond scheduling profile.")
  return scaled / d
}
const millis = (value: bigint): number => Number(value) / Number(ticksPerMillisecond)

interface Scheduled {
  readonly id: number
  readonly due: bigint
  readonly kind: "timer" | "frame" | "motion"
  readonly run: () => Promise<unknown>
}

interface LiveMotion {
  readonly motion: MotionEvent
  readonly task: Scheduled
}

export interface WaitResult {
  readonly site: DomSite
  readonly reduced: boolean
  readonly scope: string
  readonly outcome: "settled" | "stranded" | "unknown"
  readonly events: readonly string[]
  readonly blocked: readonly Record<string, unknown>[]
  readonly trace: readonly Record<string, unknown>[]
  readonly unboundedDelay: boolean
  readonly choices: readonly number[]
  readonly waitingPromise: number
  readonly reason?: string
}

export class Schedule {
  private time = 0n
  private zone: ExactZone = zeroZone(2)
  private nextTask = 0
  private readonly tasks: Scheduled[] = []
  private readonly cancelled = new Set<number>()
  private readonly microtasks: (() => Promise<unknown>)[] = []
  private motion: LiveMotion[] = []
  private prior: DomSnapshot | undefined
  private revision = -1
  private blocked: Record<string, unknown>[] = []
  private readonly observed: { site: DomSite; promise: PendingPromise; start: number }[] = []
  private readonly promiseIds = new WeakMap<PendingPromise, number>()
  private nextPromise = 0
  readonly promiseCallbacks = new WeakMap<Native, PendingPromise>()
  private activeTask: Scheduled | undefined
  private readonly locations = new Map<string, number>()
  private readonly trace: Record<string, unknown>[] = []
  readonly encounteredChoices: number[] = []
  readonly snapshots: DomSnapshot[] = []
  readonly constructing: PendingPromise[] = []
  constructor(
    readonly context: Context,
    readonly tree: DomTree,
    readonly styles: DomStyles,
    readonly events: DomEvents,
    readonly cap: number,
    readonly motionEnabled: boolean,
    readonly choices: readonly number[],
    readonly signal?: AbortSignal,
    readonly deadline?: number
  ) {}

  private schedule(delta: bigint, kind: Scheduled["kind"], run: () => Promise<unknown>): Scheduled {
    const task = { id: ++this.nextTask, due: this.time + delta, kind, run }
    this.tasks.push(task)
    return task
  }

  setTimer(kind: "timer" | "frame", callback: Value, ms: unknown, args: readonly Value[], site: CssSite): number {
    const raw = kind === "frame" ? 16 : Number(ms ?? 0)
    if (!Number.isSafeInteger(raw) || raw > 2_147_483_647) throw new Unsupported(site, "Timer delay requires Web IDL conversion or document clock throttling.")
    const interval = BigInt(Math.max(0, raw)) * ticksPerMillisecond
    const task = this.schedule(interval, kind, async () => await this.context.invoke(callback, kind === "frame" ? [millis(this.time)] : args, site))
    this.trace.push({ action: "schedule", task: task.id, kind, dueMs: millis(task.due) })
    return task.id
  }

  clear(id: Value): void {
    if (typeof id === "number") this.cancelled.add(id)
  }

  async microtask(callback: () => Promise<unknown>): Promise<void> {
    this.microtasks.push(callback)
  }

  async notify(promise: PendingPromise, callback: (settled: PendingPromise) => Promise<unknown>): Promise<void> {
    if (promise.status === "pending") promise.handlers.push(callback)
    else await this.microtask(async () => await callback(promise))
  }

  private promiseId(promise: PendingPromise): number {
    const current = this.promiseIds.get(promise)
    if (current !== undefined) return current
    const id = ++this.nextPromise
    this.promiseIds.set(promise, id)
    return id
  }

  async resolve(promise: PendingPromise, value: Value, rejected = false): Promise<void> {
    if (promise.status !== "pending" || promise.locked) return
    promise.locked = true
    if (!rejected && value instanceof PendingPromise) {
      if (value === promise) {
        await this.settle(promise, "TypeError: promise cannot resolve to itself.", true)
        return
      }
      promise.dependencies.add(value)
      await this.notify(value, async (settled) => await this.settle(promise, settled.value, settled.status === "rejected"))
      return
    }
    await this.settle(promise, value, rejected)
  }

  private async settle(promise: PendingPromise, value: Value, rejected: boolean): Promise<void> {
    promise.status = rejected ? "rejected" : "fulfilled"
    promise.value = value
    this.trace.push({
      action: promise.status,
      promise: this.promiseId(promise),
      site: promise.site.line,
      atMs: millis(this.time),
      causalTask: this.activeTask?.id,
      causalTaskKind: this.activeTask?.kind,
    })
    for (const handler of promise.handlers.splice(0)) await this.microtask(async () => await handler(promise))
  }

  observe(promise: PendingPromise, site: DomSite): void {
    this.observed.push({ promise, site, start: this.trace.length })
  }

  listener(type: string, callback?: Value): void {
    if (!["transitionend", "transitioncancel", "animationend", "animationcancel"].includes(type)) return
    if (callback instanceof Native) this.promiseCallbacks.get(callback)?.eventTypes.add(type)
    for (const promise of this.constructing) promise.eventTypes.add(type)
  }

  flush(): DomSnapshot {
    if (this.prior !== undefined && this.revision === this.tree.revision) return this.prior
    const next = this.tree.snapshot(this.styles.markers)
    if (this.snapshots.length >= this.cap) throw new Unsupported(this.tree.body.site, "Rendered state exploration exceeded the configured state budget.")
    this.snapshots.push(next)
    if (this.motionEnabled) {
      const related = this.events.listeners.filter((item) => !item.removed && ["transitionend", "transitioncancel", "animationend", "animationcancel"].includes(item.event))
      // Only clocks on an event route can affect a listener. Stop at a shadow
      // boundary because CSS animation and transition events are not composed.
      const subjects = next.connected.filter(
        (node) =>
          this.motion.some((item) => item.motion.node === node) ||
          related.some((item) => eventParents(node, false).includes(item.target)) ||
          (related.length === 0 && this.styles.sheet.rules.some((rule) => rule.declarations.some((item) => item.property.startsWith("animation"))))
      )
      const projected = motionEvents(
        this.styles,
        this.prior,
        next,
        this.motion.map((item) => item.motion),
        subjects
      )
      this.blocked.push(...projected.blocked)
      const nextMotion: LiveMotion[] = []
      for (const item of projected.sources) {
        const old = this.motion.find((event) => event.motion === item)
        if (old !== undefined) {
          nextMotion.push(old)
          continue
        }
        const due = ticks(item.end, item.node.site)
        const task = this.schedule(due, "motion", async () => {
          const property = item.type === "animationend" ? "animationName" : "propertyName"
          const fields = new Map<string, Value>([
            [property, item.name],
            ["elapsedTime", Number(item.duration[0]) / Number(item.duration[1]) / 1000],
            ["pseudoElement", ""],
          ])
          this.trace.push({ action: "event", type: item.type, node: label(item.node), property: item.name, atMs: millis(this.time) })
          await this.events.dispatch(new DomEvent(item.type, item.node, true, false, false, fields))
        })
        this.trace.push({ action: "schedule", task: task.id, kind: "css", target: label(item.node), type: item.type, name: item.name, dueMs: millis(task.due) })
        nextMotion.push({ motion: item, task })
      }
      for (const old of this.motion)
        if (!nextMotion.includes(old) && old.task.due >= this.time && this.tasks.includes(old.task)) {
          this.cancelled.add(old.task.id)
          const item = old.motion
          if (related.some((entry) => entry.event.endsWith("cancel"))) throw new Unsupported(item.node.site, "A cancelled CSS event needs an elapsed active-time replay.")
        }
      this.motion = nextMotion
    }
    this.prior = next
    this.revision = this.tree.revision
    return next
  }

  private nextChoice(ready: readonly Scheduled[]): Scheduled {
    if (ready.length === 1) return ready[0]!
    const option = this.choices[this.encounteredChoices.length] ?? 0
    this.encounteredChoices.push(ready.length)
    return ready[option] ?? ready[0]!
  }

  async run(): Promise<void> {
    for (let work = 0; work <= this.cap; work += 1) {
      if (this.signal?.aborted) throw new Unsupported(this.tree.body.site, "The DOM analysis was cancelled.")
      if (this.deadline !== undefined && performance.now() > this.deadline) throw new Unsupported(this.tree.body.site, "Timed DOM exploration timed out.")
      const micro = this.microtasks.shift()
      if (micro !== undefined) {
        await micro()
        continue
      }
      this.flush()
      const tasks = this.tasks.filter((item) => !this.cancelled.has(item.id))
      if (tasks.length === 0) {
        this.activeTask = undefined
        return
      }
      const least = tasks.reduce((min, item) => (item.due < min ? item.due : min), tasks[0]!.due)
      const remaining = delay(this.zone)
      // Event transitions are urgent once the first remaining nominal event
      // can fire. Both constraints encode the same equality over clock and zero.
      const next = intersectAll(remaining, [
        { i: 1, j: 0, value: least * oneTimeUnit, strict: false },
        { i: 0, j: 1, value: -least * oneTimeUnit, strict: false },
      ])
      if (next === undefined) throw new Unsupported(this.tree.body.site, "A queued timer has an unreachable scheduling zone.")
      this.zone = next
      const simultaneous = tasks.filter((item) => item.due === least)
      // Timers queued from one task source retain registration order. A
      // coincident rendering event uses a different task source.
      const firstTimer = simultaneous.find((item) => item.kind === "timer")
      const ready = simultaneous.filter((item) => item.kind !== "timer" || item === firstTimer)
      const task = this.nextChoice(ready)
      this.tasks.splice(this.tasks.indexOf(task), 1)
      this.time = task.due
      this.trace.push({ action: "deliver", task: task.id, kind: task.kind, atMs: millis(this.time), clockNs: sampleZone(this.zone) })
      this.activeTask = task
      try {
        await task.run()
      } catch (error) {
        if (!(error instanceof JsError)) throw error
        this.trace.push({ action: "task-error", error: String(error.value), task: task.id })
      }
    }
    throw new Unsupported(this.tree.body.site, "Timed DOM exploration exceeded the configured task budget.")
  }

  results(scope: string, reason?: string): WaitResult[] {
    const unboundedDelay = hasUnboundedDelay(delay(this.zone))
    const found: WaitResult[] = []
    for (const item of this.observed) {
      const events = new Set<string>()
      const seen = new Set<PendingPromise>()
      const pending = [item.promise]
      while (pending.length > 0) {
        const member = pending.pop()!
        if (seen.has(member)) continue
        seen.add(member)
        for (const type of member.eventTypes) events.add(type)
        pending.push(...member.dependencies)
      }
      if (events.size === 0) continue
      const key = `${item.site.file}:${item.site.line}:${item.site.column ?? 1}`
      const index = this.locations.get(key) ?? 0
      this.locations.set(key, index + 1)
      const outcome = reason !== undefined ? "unknown" : item.promise.status !== "pending" ? "settled" : "stranded"
      found.push({
        site: item.site,
        reduced: this.tree.environment.reducedMotion === "reduce",
        scope: `${scope}:${key}#${index}`,
        outcome,
        events: [...events],
        blocked: [...this.blocked],
        trace: this.trace.slice(item.start),
        unboundedDelay: outcome === "stranded" && unboundedDelay,
        choices: [...this.choices],
        waitingPromise: this.promiseId(item.promise),
        ...(reason === undefined ? {} : { reason }),
      })
    }
    return found
  }

  async catchPromise(promise: PendingPromise, error: unknown): Promise<void> {
    if (!(error instanceof JsError)) throw error
    await this.resolve(promise, error.value, true)
  }
}
