import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import type { AnalysisInput } from "../../../kernel/analysis"
import { Boundary, HISTORY, location, seq, term, type Issue, type Observation, type Site } from "./model"
import type { Scheduler } from "./schedule"
import { JavaScriptThrow, RecordValue, isPrimitive, type Value } from "./values"

interface Entry {
  readonly href: string
  readonly state: Value
  readonly ambientQuery: boolean
}

interface Write {
  readonly kind: "Push" | "Replace"
  readonly source: Site
  readonly id: number
  readonly stamp: number
  readonly destination: string
  readonly parent?: number
}

interface Traversal {
  readonly kind: "Back" | "Forward" | "Traverse"
  readonly delta: number
  readonly serial: number
  readonly before: number
  readonly end: number
  readonly destination: string
}

type HistoryOperation = Write | Traversal

interface Rate {
  readonly windowMs: number
  readonly maxCalls: number
}

export const historyRate = (input: AnalysisInput): Rate | string | undefined => {
  const options = input.options?.get(HISTORY)
  const window = options?.windowMs
  const max = options?.maxCalls
  if (window === undefined && max === undefined) return undefined
  if (typeof window !== "number" || typeof max !== "number" || !Number.isSafeInteger(window) || !Number.isSafeInteger(max) || window < 1 || max < 1)
    return "A History write budget needs positive integer options windowMs and maxCalls."
  return { windowMs: window, maxCalls: max }
}

const cloneState = (value: Value, node: Node | undefined, seen = new Map<Value, Value>()): Value => {
  if (isPrimitive(value)) return value
  const known = seen.get(value)
  if (known !== undefined) return known
  if (Array.isArray(value)) {
    const result: Value[] = []
    seen.set(value, result)
    for (const [index, member] of value.entries()) if (index in value) result[index] = cloneState(member, node, seen)
    result.length = value.length
    return result
  }
  if (value instanceof RecordValue && value.type === "Object") {
    const result = new RecordValue()
    seen.set(value, result)
    for (const [key, member] of value.fields) result.fields.set(key, cloneState(member, node, seen))
    return result
  }
  throw new Boundary("The History state needs structured serialization beyond modeled records and arrays.", node)
}

const isWrite = (step: HistoryOperation): step is Write => step.kind === "Push" || step.kind === "Replace"
const encoded = (step: HistoryOperation, parent?: number): string => {
  if (step.kind === "Push") return term("Push", step.id, parent !== undefined && step.parent === parent)
  if (step.kind === "Replace") return term("Replace", step.id)
  if (step.kind === "Traverse") return term("Traverse", step.delta)
  return step.kind
}

export class History {
  private readonly entries: Entry[]
  readonly operations: HistoryOperation[] = []
  private readonly sites = new Map<string, number>()
  private readonly backEvents: { readonly before: number; readonly end: number; readonly start: number; readonly serial: number }[] = []
  private readonly effects = new Map<string, Map<number, Write[]>>()
  private readonly attempts: Write[] = []
  private cursor: number
  private state: Value
  private traversal = 0

  constructor(
    readonly schedule: Scheduler,
    readonly base: URL,
    readonly predecessor: boolean,
    readonly rate: Rate | string | undefined,
    readonly site: (node: Node) => Site,
    readonly rows: Observation[],
    readonly issues: Issue[],
    readonly enabled: boolean
  ) {
    this.entries = predecessor
      ? [
          { href: new URL("#previous", base).href, state: null, ambientQuery: true },
          { href: base.href, state: null, ambientQuery: true },
        ]
      : [{ href: base.href, state: null, ambientQuery: true }]
    this.cursor = this.entries.length - 1
  }

  get href(): string {
    return this.entries[this.cursor]!.href
  }

  get ambientQuery(): boolean {
    return this.entries[this.cursor]!.ambientQuery
  }

  get length(): number {
    return this.entries.length
  }

  get currentState(): Value {
    return this.state ?? null
  }

  async go(delta: number, dispatch: (state: Value, serial: number) => Promise<unknown>, external = false): Promise<void> {
    if (delta === 0) throw new Boundary("Reload needs a new document lifecycle.")
    const target = this.cursor + delta
    if (target < 0 || target >= this.entries.length) return
    const serial = ++this.traversal
    const pos = this.operations.length
    const state = cloneState(this.entries[target]!.state, undefined)
    const before = this.cursor
    const end = this.entries.length - 1
    this.operations.push({ serial, delta, kind: delta === -1 ? "Back" : delta === 1 ? "Forward" : "Traverse", before, end, destination: this.entries[target]!.href })
    this.cursor = target
    this.state = state
    if (external && delta < 0) this.backEvents.push({ before, end, serial, start: pos + 1 })
    await this.schedule.within({ popstate: serial }, async () => await dispatch(state, serial))
  }

  write(kind: "Push" | "Replace", stateValue: Value, href: string | undefined, node: Node): void {
    const source = this.site(node)
    const key = location(source)
    const id = this.sites.get(key) ?? this.sites.size + 1
    this.sites.set(key, id)
    let destination: URL
    try {
      destination = new URL(href ?? this.href, this.href)
    } catch {
      throw new JavaScriptThrow(undefined, "SecurityError")
    }
    const current = new URL(this.href)
    if (
      destination.origin !== current.origin ||
      destination.protocol !== current.protocol ||
      destination.username !== current.username ||
      destination.password !== current.password
    )
      throw new JavaScriptThrow(undefined, "SecurityError")
    const state = cloneState(stateValue === undefined ? null : stateValue, node)
    const { popstate, effect, commit } = this.schedule.context
    const step: Write = { kind, id, source, stamp: this.schedule.now, destination: destination.href, ...(popstate === undefined ? {} : { parent: popstate }) }
    this.attempts.push(step)
    this.rateObservation(step)
    this.operations.push(step)
    const ambientQuery = this.ambientQuery && (href === undefined || href === "" || href.startsWith("#"))
    if (effect !== undefined && commit !== undefined) {
      const commits = this.effects.get(effect) ?? new Map<number, Write[]>()
      this.effects.set(effect, commits)
      const batch = commits.get(commit) ?? []
      commits.set(commit, batch)
      batch.push(step)
    }
    if (kind === "Push") {
      this.entries.splice(++this.cursor, this.entries.length, { href: destination.href, state, ambientQuery })
    } else this.entries[this.cursor] = { href: destination.href, state, ambientQuery }
    this.state = cloneState(state, node)
  }

  private rateObservation(step: Write): void {
    if (!this.enabled) return
    const budget = this.rate
    if (typeof budget === "string") {
      this.issues.push({ rule: HISTORY, site: step.source, reason: budget })
      return
    }
    if (budget === undefined) return
    const seen = new Map<number, number>()
    for (const prior of this.attempts) {
      if (prior.stamp + budget.windowMs <= step.stamp) continue
      seen.set(prior.stamp, (seen.get(prior.stamp) ?? 0) + 1)
    }
    if (seen.size > 24) {
      this.issues.push({ rule: HISTORY, site: step.source, reason: "The write budget has more than 24 distinct nominal time buckets." })
      return
    }
    const bursts = [...seen].map(([stamp, count]) => ({ stamp, count }))
    this.rows.push({
      rule: HISTORY,
      site: step.source,
      obligation: "history write budget",
      proposition: term("WithinWriteBudget", seq(bursts.map(({ stamp, count }) => term("WriteBurst", stamp, count))), step.stamp, budget.windowMs, budget.maxCalls),
      property: "History writes fit the configured rate budget on the modeled clock.",
      violation: "History writes exceed the configured rate budget on the modeled clock.",
      model: { action: step.kind, destination: step.destination, windowMs: budget.windowMs, maxCalls: budget.maxCalls, at: step.stamp, bursts, clock: "nominal milliseconds" },
    })
  }

  finish(): void {
    if (!this.enabled) return
    const [first, second] = this.backEvents
    if (first && second) {
      this.backObservation(first, second)
    } else if (first) {
      const lane = this.operations.slice(first.start)
      for (const write of lane.filter(isWrite)) {
        if (write.parent !== first.serial) continue
        this.rows.push({
          rule: HISTORY,
          site: write.source,
          obligation: "repeated Back progress",
          proposition: term("BackProgress", term("HistoryState", first.before, first.end), seq(lane.map((step) => encoded(step, first.serial))), seq([]), write.id),
          property: "Repeated same-document Back traversal can make progress in the explored history.",
          violation: "The history handler replenishes entries across successive Back traversals.",
          model: { initial: { cursor: first.before, end: first.end }, first: lane, second: [], history: this.operations },
        })
      }
    }
    for (const [owner, commits] of this.effects) {
      const groups = [...commits].map(([commit, writes]) => ({ commit, writes }))
      for (let index = 0; index < groups.length; index += 1) {
        const firstCommit = groups[index]!
        const secondCommit = groups[index + 1]
        const thirdCommit = groups[index + 2]
        const consecutive = secondCommit?.commit === firstCommit.commit + 1 && thirdCommit?.commit === secondCommit.commit + 1
        const left = firstCommit.writes
        const center = consecutive ? secondCommit.writes : []
        const right = consecutive ? thirdCommit.writes : []
        for (const write of left) {
          this.rows.push({
            rule: HISTORY,
            site: write.source,
            obligation: "reactive History feedback",
            proposition: term(
              "EffectHistoryProgress",
              seq(left.map((step) => encoded(step))),
              seq(center.map((step) => encoded(step))),
              seq(right.map((step) => encoded(step))),
              write.id
            ),
            property: "The effect does not keep pushing entries across three consecutive modeled commits.",
            violation: "The effect pushes a History entry across three consecutive modeled commits.",
            model: { effect: owner, commits: [firstCommit.commit, secondCommit?.commit, thirdCommit?.commit], writes: [left, center, right] },
          })
        }
      }
    }
  }

  private backObservation(first: (typeof this.backEvents)[number], second: (typeof this.backEvents)[number]): void {
    const left = this.operations.slice(first.start, second.start - 1)
    const right = this.operations.slice(second.start)
    for (const write of [...left, ...right].filter(isWrite)) {
      if (write.parent !== first.serial && write.parent !== second.serial) continue
      if (left.length > 20 || right.length > 20) {
        this.issues.push({ rule: HISTORY, site: write.source, reason: "The Back traces exceed the history composition bound." })
        continue
      }
      this.rows.push({
        rule: HISTORY,
        site: write.source,
        obligation: "repeated Back progress",
        proposition: term(
          "BackProgress",
          term("HistoryState", first.before, first.end),
          seq(left.map((step) => encoded(step, first.serial))),
          seq(right.map((step) => encoded(step, second.serial))),
          write.id
        ),
        property: "Repeated same-document Back traversal can make progress in the explored history.",
        violation: "The history handler replenishes entries across successive Back traversals.",
        model: { initial: { cursor: first.before, end: first.end }, first: left, second: right, history: this.operations },
      })
    }
  }
}
