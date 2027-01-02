import { performance } from "node:perf_hooks"
import type { Node } from "../../../lang/ts"
import { Bound, Scheduler, continueRun } from "../storage/scheduler"
import { Future, ScriptThrow, Unknown, undef, type Completion, type Realm, type Run, type Value } from "../storage/values"
import { LoopOpaque, locationOf, type Site, type TaskSource } from "./model"
import { LoopTime, timerDelay } from "./time"
import {
  LoopChoice,
  type CauseNode,
  type Checkpoint,
  type ChoiceKind,
  type Job,
  type JobOptions,
  type PromiseRecord,
  type Selection,
  type Start,
  type TimerJob,
  type Transition,
} from "./scheduler-model"

interface CheckpointState {
  readonly sites: Map<string, Site>
  readonly jobs: TaskSource[]
  readonly seen: Map<string, { readonly at: number; readonly trace: number }>
}

export class LoopSchedule extends Scheduler {
  readonly time: LoopTime
  readonly ledger: CauseNode[] = []
  readonly transitions: Transition[] = []
  readonly inputs = new Map<string, number>()
  readonly rejections: PromiseRecord[] = []
  readonly checkpoints: Checkpoint[] = []
  readonly waiting: Job[] = []
  readonly micro: Job[] = []
  active?: Job
  turnSource?: Job
  cause = -1
  callSite?: Site
  capture?: (jobs: readonly Job[]) => string | undefined
  onReject?: (future: Future, record: PromiseRecord) => Run<void>
  onHandled?: (future: Future, record: PromiseRecord) => Run<void>
  private readonly outstanding = new WeakSet<Future>()
  private pendingNotify = new Set<Future>()
  private readonly futureRecords = new WeakMap<Future, PromiseRecord>()
  private readonly forwardingOnly = new WeakMap<Future, number>()
  private forwardSettlements = 0
  private readonly keyCounts = new Map<string, number>()
  private readonly timers = new Set<number>()
  private readonly checkpointHooks: (() => void)[] = []
  private readonly nextAfterCheckpoint: (() => void)[] = []
  private pendingCheckpoint?: CheckpointState
  private inCheckpoint = false
  private nextTimer = 1
  private nextPromise = 1
  private index = 0
  private operations = 0
  private steps = 0
  private turnId = 0
  private enqueueParents?: readonly [number, number]
  stopped = false

  constructor(
    readonly selection: readonly Selection[],
    readonly maxSteps: number,
    maxStamps: number,
    clockResolution: 1 | 8,
    signal?: AbortSignal,
    deadline?: number
  ) {
    super([], signal, deadline)
    this.time = new LoopTime(maxStamps, clockResolution)
  }

  override get agent(): number {
    return this.active === undefined ? 0 : this.active.realm.agent
  }
  override get turn(): number {
    return this.turnId
  }
  override get realm(): Realm {
    if (this.active === undefined) throw new Error("A browser job must own the active realm.")
    return this.active.realm
  }

  override tick(): void {
    if (this.signal?.aborted) throw new Bound("Browser schedule exploration was cancelled.")
    if (this.deadline !== undefined && performance.now() >= this.deadline) throw new Bound("Browser schedule exploration timed out.")
    if (++this.operations > 10_000) throw new Bound("Browser execution reached the 10,000-operation bound.")
  }

  requireReplayConsumed(): void {
    if (this.index !== this.selection.length) throw new Bound("The completed browser trace did not consume the supplied replay decisions.")
  }

  choose<T>(items: readonly T[], kind: ChoiceKind, key: string): T {
    if (items.length === 0) throw new Error("A browser choice needs a legal successor.")
    if (items.length === 1) return items[0]!
    const chosen = this.selection[this.index++]
    if (chosen === undefined) throw new LoopChoice(kind, key, items.length)
    if (chosen.kind !== kind || chosen.key !== key || chosen.index < 0 || chosen.index >= items.length) throw new Bound("The browser replay diverged at " + key + ".")
    if (kind === "input") this.inputs.set(key, chosen.index)
    return items[chosen.index]!
  }

  override pick<T>(items: readonly T[]): T {
    return this.choose(items, "schedule", String(this.steps))
  }

  mark(operation: string, site?: Site, detail?: Readonly<Record<string, unknown>>): number {
    const step = this.transitions.length
    this.transitions.push({
      step,
      operation,
      ...(this.active === undefined ? {} : { task: this.active.key, source: this.active.source }),
      ...(this.cause < 0 ? {} : { cause: this.cause }),
      time: this.time.current,
      ...(site === undefined ? {} : { site }),
      ...(detail === undefined ? {} : { detail }),
    })
    return step
  }

  addCause(label: string, parents: readonly [number, number], site?: Site): number {
    return this.ledger.push({ registrar: parents[0], settler: parents[1], label, task: this.active?.key, ...(site === undefined ? {} : { site }) }) - 1
  }

  async *withCause(label: string, site: Site, registrar: number, run: Start): Run<void> {
    const previous = this.cause
    this.cause = this.addCause(label, [registrar, previous], site)
    try {
      const action = run()
      if (action !== undefined) yield* action
    } finally {
      this.cause = previous
    }
  }

  timerFor(start: number): TimerJob | undefined {
    const next = [this.cause]
    const seen = new Set<number>()
    while (next.length > 0) {
      const id = next.shift()!
      if (id < 0 || seen.has(id)) continue
      seen.add(id)
      const known = this.timerCauses.get(id)
      if (known?.start === start) return known
      const cause = this.ledger[id]!
      next.push(cause.settler, cause.registrar)
    }
    return undefined
  }

  hasTimerAncestor(): boolean {
    const next = [this.cause]
    const seen = new Set<number>()
    while (next.length > 0) {
      const id = next.pop()!
      if (id < 0 || seen.has(id)) continue
      seen.add(id)
      if (this.timerCauses.has(id)) return true
      const cause = this.ledger[id]!
      next.push(cause.registrar, cause.settler)
    }
    return false
  }

  private readonly timerCauses = new Map<number, TimerJob>()

  enqueue(realm: Realm, source: TaskSource, label: string, run: Start, options: JobOptions = {}): Job {
    const parents = options.parents ?? this.enqueueParents ?? [this.cause, -1]
    const parent = (source === "Microtask" && parents[1] >= 0 ? this.ledger[parents[0]]?.task : undefined) ?? this.active?.key ?? "page"
    const base = JSON.stringify([parent, source, label, options.site === undefined ? undefined : locationOf(options.site)])
    const ordinal = (this.keyCounts.get(base) ?? 0) + 1
    this.keyCounts.set(base, ordinal)
    const key = parent + "/" + label + (options.site === undefined ? "" : "@" + locationOf(options.site)) + "#" + ordinal
    const job = { key, realm, source, label, queue: options.queue ?? source, parents, run, ...options }
    if (source === "Microtask") {
      this.micro.push(job)
      if (options.site !== undefined) this.pendingCheckpoint?.sites.set(locationOf(options.site), options.site)
    } else this.waiting.push(job)
    this.mark("queue " + label, options.site, {
      job: key,
      source,
      queue: job.queue,
      parallel: job.parallel ?? false,
      parents,
      ...(job.timer === undefined ? {} : { timer: job.timer }),
    })
    return job
  }

  override microtask(realm: Realm, label: string, run: Start): void {
    const parent = this.enqueueParents?.[0]
    const site = parent === undefined ? undefined : this.ledger[parent]?.site
    this.enqueue(realm, "Microtask", label, run, { site })
  }

  setTimer(realm: Realm, requested: number, site: Site, run: Start, repeat: boolean, id = this.nextTimer++, inherited?: number): number {
    const nesting = inherited ?? (this.active?.timer === undefined ? 0 : this.active.timer.nesting + 1)
    const timer = { id, start: this.time.current, requested, nesting, minimum: timerDelay(requested, nesting) }
    this.timers.add(id)
    this.enqueue(
      realm,
      "Timer",
      repeat ? "Interval" : "Timeout",
      async function* (this: LoopSchedule): Run<void> {
        if (!this.timers.has(id)) return
        try {
          const body = run()
          if (body !== undefined) yield* body
        } catch (error) {
          if (!(error instanceof ScriptThrow)) throw error
          this.mark("callback threw", site, { name: error.name })
        }
        if (repeat) {
          const parent = this.cause
          // Callback cleanup can drain microtasks before the initialization
          // algorithm repeats. Capture timer identity and recheck cancellation
          // after that checkpoint.
          this.nextAfterCheckpoint.push(() => {
            if (!this.timers.has(id)) return
            const previous = this.cause
            this.cause = parent
            try {
              this.setTimer(realm, requested, site, run, true, id, nesting + 1)
            } finally {
              this.cause = previous
            }
          })
        } else this.timers.delete(id)
      }.bind(this),
      { timer, site, parallel: true }
    )
    return id
  }

  clearTimer(id: number): void {
    this.timers.delete(id)
  }

  handleState(): readonly unknown[] {
    return [this.nextTimer, [...this.timers], this.forwardSettlements]
  }

  override observe(future: Future, callback: (completion: Completion) => void, forwarding = false): void {
    if (forwarding && future.completion === undefined) this.forwardingOnly.set(future, (this.forwardingOnly.get(future) ?? 0) + 1)
    const record = this.record(future)
    const registrar = this.cause
    if (record.handled < 0) record.handled = this.mark("promise handled", record.site, { promise: record.id })
    this.pendingNotify.delete(future)
    if (this.outstanding.delete(future)) {
      const realm = this.realm
      this.enqueue(realm, "DomManipulation", "Notify a late rejection handler", () => this.onHandled?.(future, record), {
        site: record.site,
        parents: [this.cause, record.settleCause],
      })
    }
    super.observe(future, (completion) => {
      const previous = this.enqueueParents
      this.enqueueParents = [registrar, record.settleCause]
      try {
        callback(completion)
      } finally {
        this.enqueueParents = previous
      }
    })
  }

  record(future: Future, site?: Site): PromiseRecord {
    const existing = this.futureRecords.get(future)
    if (existing !== undefined) return existing
    const anchor = site ?? this.callSite ?? this.ledger[this.cause]?.site ?? this.active?.site
    const record = { id: this.nextPromise++, site: anchor, settleCause: -1, handled: -1, rejected: -1, checkpoint: -1, dispatched: -1, notificationQueued: false }
    this.futureRecords.set(future, record)
    return record
  }

  override settle(future: Future, completion: Completion): void {
    if (future.completion !== undefined) return
    if (this.forwardingOnly.delete(future)) this.forwardSettlements += 1
    const record = this.record(future)
    record.settleCause = this.cause
    const step = this.mark(completion.ok ? "promise fulfilled" : "promise rejected", record.site, { promise: record.id })
    if (!completion.ok) {
      record.rejected = step
      this.rejections.push(record)
      if (record.handled < 0) this.pendingNotify.add(future)
    }
    super.settle(future, completion)
  }

  override resolve(future: Future, value: Value): void {
    if (future.completion !== undefined) return
    if (value instanceof Unknown) throw new Bound("Promise resolution depends on an unavailable value or thenable.")
    if (value === future) {
      this.settle(future, { ok: false, error: new ScriptThrow(undefined, "TypeError", "A promise cannot resolve to itself") })
    } else if (value instanceof Future) {
      future.dependencies = [value]
      const realm = this.realm
      this.enqueue(
        realm,
        "Microtask",
        "Adopt promise",
        () => {
          this.observe(
            value,
            (completion) => {
              this.enqueue(realm, "Microtask", "Forward promise settlement", () => this.settle(future, completion), {
                signature: () => [future, completion.ok, completion.ok ? completion.value : completion.error.value],
              })
            },
            true
          )
        },
        { signature: () => [future, value] }
      )
    } else this.settle(future, { ok: true, value })
  }

  promiseState(value: Future): readonly unknown[] | null {
    // Forwarding targets are dormant until their source settles. The
    // settlement epoch in the snapshot rules out ignoring any forwarded
    // result on a recurrent interval. Ordinary JavaScript reactions retain
    // their continuations and make this projection unavailable.
    const forwarding = this.forwardingOnly.get(value) ?? 0
    if (value.reactions.length !== forwarding) return null
    const completion = value.completion
    return [value.dependencies, forwarding, completion === undefined ? undefined : completion.ok ? ["fulfilled", completion.value] : ["rejected", completion.error.value]]
  }

  afterCheckpoint(run: () => void): void {
    this.checkpointHooks.push(run)
  }

  async callbackCheckpoint(realm: Realm): Promise<void> {
    if (this.inCheckpoint) return
    const task = this.active
    const cause = this.cause
    try {
      await this.checkpointFor(realm)
    } finally {
      this.active = task
      this.cause = cause
    }
  }

  private notify(realm: Realm): void {
    if (this.pendingNotify.size === 0) return
    const list = [...this.pendingNotify]
    this.pendingNotify.clear()
    const checkpoint = this.mark("checkpoint snapshots pending rejections")
    for (const future of list) {
      const record = this.record(future)
      record.checkpoint = checkpoint
      record.notificationQueued = true
    }
    this.enqueue(
      realm,
      "DomManipulation",
      "Report rejected promises",
      async function* (this: LoopSchedule) {
        for (const future of list) {
          const record = this.record(future)
          record.dispatched = this.mark("check whether the rejection is still unhandled", record.site, { promise: record.id })
          if (record.handled >= 0) continue
          this.mark("dispatch unhandledrejection", record.site, { promise: record.id })
          if (this.onReject !== undefined) {
            const dispatch = this.onReject
            const site = record.site ?? this.active?.site
            if (site === undefined) yield* dispatch(future, record)
            else yield* this.withCause("Dispatch promise rejection", site, record.settleCause, () => dispatch(future, record))
          }
          if (record.handled < 0) this.outstanding.add(future)
        }
      }.bind(this),
      { parents: [-1, -1] }
    )
  }

  private async execute(job: Job): Promise<void> {
    this.active = job
    this.cause = this.addCause(job.label, job.parents, job.site)
    if (job.timer !== undefined) this.timerCauses.set(this.cause, job.timer)
    this.mark("start " + job.label, job.site, job.timer === undefined ? undefined : { timer: job.timer })
    try {
      const run = job.run()
      if (run === undefined) return
      let result = await run.next(undef)
      while (!result.done) {
        if (result.value.kind === "pause") result = await run.next(undef)
        else if (result.value.kind === "wait") {
          const future = result.value.future
          this.observe(future, (completion) => {
            this.enqueue(
              job.realm,
              "Microtask",
              "Resume suspended script",
              async function* () {
                yield* continueRun(run, completion)
              },
              { site: job.site }
            )
          })
          return
        } else throw new Bound("A browser task suspended with an unsupported blocking operation.")
      }
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      this.mark("uncaught JavaScript exception", job.site, { name: error.name })
    } finally {
      this.active = undefined
      this.cause = -1
    }
  }

  private async checkpointFor(realm: Realm): Promise<void> {
    this.inCheckpoint = true
    const state: CheckpointState = { sites: new Map(), jobs: [], seen: new Map() }
    this.pendingCheckpoint = state
    for (const job of this.micro) if (job.site !== undefined) state.sites.set(locationOf(job.site), job.site)
    while (this.micro.length > 0) {
      this.tick()
      if (++this.steps > this.maxSteps) throw new Bound("The event loop reached its task and microtask step bound.")
      const signature = this.capture?.(this.micro)
      if (signature !== undefined) {
        const previous = state.seen.get(signature)
        if (previous !== undefined) {
          this.checkpoints.push({
            sites: [...state.sites.values()],
            jobs: state.jobs.slice(previous.at),
            queued: this.micro.length,
            cycle: { before: signature, after: signature, first: previous.trace, last: this.transitions.length },
          })
          this.stopped = true
          return
        }
        state.seen.set(signature, { at: state.jobs.length, trace: this.transitions.length })
      }
      state.jobs.push("Microtask")
      await this.execute(this.micro.shift()!)
    }
    this.pendingCheckpoint = undefined
    if (state.sites.size > 0) this.checkpoints.push({ sites: [...state.sites.values()], jobs: state.jobs, queued: 0 })
    this.notify(realm)
    for (const hook of this.checkpointHooks) hook()
    for (const hook of this.nextAfterCheckpoint.splice(0)) hook()
    this.inCheckpoint = false
  }

  private legalNextJobs(): Job[] {
    const queues = new Set<string>()
    const timers: TimerJob[] = []
    return this.waiting.filter((job) => {
      if (job.timer !== undefined) {
        const timer = job.timer
        const held = timers.some((older) => older.minimum <= timer.minimum)
        timers.push(timer)
        return !held
      }
      if (job.parallel) return job.enabled?.() !== false
      if (queues.has(job.queue)) return false
      queues.add(job.queue)
      return job.enabled?.() !== false
    })
  }

  override async drain(): Promise<void> {
    while (!this.stopped) {
      this.tick()
      const candidates = this.legalNextJobs()
      if (candidates.length === 0) return
      const next = this.choose(candidates, "schedule", `job-${this.steps}`)
      if (++this.steps > this.maxSteps) throw new Bound("The event loop reached its task and microtask step bound.")
      if (!this.time.advance(next.timer?.start, next.timer?.minimum)) throw new Bound("The exact clock-zone stamp bound was reached.")
      this.waiting.splice(this.waiting.indexOf(next), 1)
      this.turnId += 1
      this.turnSource = next
      await this.execute(next)
      await this.checkpointFor(next.realm)
    }
  }

  clockOpaque(node: Node, reason: string): never {
    throw new LoopOpaque(node, reason, "web/timer-throttle-drift")
  }
}
