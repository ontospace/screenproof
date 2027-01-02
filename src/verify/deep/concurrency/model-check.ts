import { computeDigest, mintEngineReceipt, type EngineReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding } from "../../../receipt"
import type { RaceChannel, RaceTraceStep } from "../../../testing/race-explorer"
import { encodeReplayToken } from "../../../testing/replay-token"

const MAX_STATES = 1800
const MAX_DEPTH = 30
const MAX_SYNCHRONOUS_STEPS = 1600

export class ModelLimit extends Error {}

export interface Observation {
  readonly code: string
  readonly line: number
  readonly message: string
  readonly actual: number
  readonly limit: number
  readonly detail: string
}

export interface Resume {
  readonly label: string
  readonly value: unknown
  readonly throws?: boolean
}

export interface Suspension {
  readonly label: string
  readonly kind: "microtask" | "task"
  readonly resume: () => readonly Resume[]
}

export interface Actor {
  readonly name: string
  readonly channel?: RaceChannel
  readonly initiallyEnabled?: () => boolean
  readonly run: () => void | Promise<void> | AsyncGenerator<Suspension, unknown, Resume>
}

export interface Scenario {
  readonly actors: readonly Actor[]
  readonly observations: Observation[]
}

export interface Obligation {
  readonly code: string
  readonly line: number
  readonly property: string
  readonly bound: string
}

export interface ModelFinding<C extends string = string> {
  readonly code: C
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
  readonly trace?: readonly RaceTraceStep[]
  readonly replayToken?: string
}

export interface Evidence<C extends string = string> {
  readonly findings: ModelFinding<C>[]
  readonly proved: ReceiptClaim[]
  readonly incomplete: ReceiptFinding[]
  readonly receipts: EngineReceipt[]
  readonly blocked: Set<string>
  readonly receiptSubjects: Map<EngineReceipt, string>
  checked: number
  explored: number
}

export const emptyEvidence = <C extends string>(): Evidence<C> => ({
  findings: [],
  proved: [],
  incomplete: [],
  receipts: [],
  blocked: new Set(),
  receiptSubjects: new Map(),
  checked: 0,
  explored: 0,
})

export const incomplete = function <C extends string>(out: Evidence<C>, fileName: string, code: C, line: number, reason: string): void {
  if (out.incomplete.some((f) => f.code === `deep/concurrency/${code}` && f.location === `${fileName}:${line}` && f.message === reason)) return
  out.incomplete.push({ code: `deep/concurrency/${code}`, location: `${fileName}:${line}`, severity: "inconclusive", message: reason, level: "unverified" })
}

export const observedLevel = (out: Evidence): ProofLevel => {
  const levels = new Set([...out.proved.map((p) => p.level), ...out.findings.map((f) => f.level)])
  if (out.incomplete.length > 0 || levels.size === 0) return "unverified"
  if (levels.size === 1) return levels.values().next().value!
  if (levels.has("bounded-model-checked")) return "bounded-model-checked"
  return "static-ir-proved"
}

export interface ScheduleRun {
  readonly explored: number
  readonly snapshots: readonly Snapshot[]
  readonly issues: readonly string[]
}

interface Snapshot {
  readonly trace: readonly RaceTraceStep[]
  readonly observations: readonly Observation[]
}

interface LiveActor {
  readonly actor: Actor
  generator?: AsyncGenerator<Suspension, unknown, Resume>
  wait?: Suspension
  done: boolean
}

interface Action {
  readonly id: string
  readonly label: string
  readonly channel: RaceChannel
  readonly apply: () => Promise<void>
}

// At an await, the current task ends. Ready microtasks run before a new task.
const enabled = function (live: readonly LiveActor[]): Action[] {
  const hasMicrotask = live.some((task) => task.wait?.kind === "microtask")
  return live.flatMap((next, index) => {
    if (next.done) return []
    const channel = next.actor.channel ?? "http"
    const step = (result: IteratorResult<Suspension, unknown>): void => {
      if (result.done === true) {
        next.done = true
        delete next.wait
      } else next.wait = result.value
    }
    if (next.wait) {
      if (hasMicrotask && next.wait.kind !== "microtask") return []
      return next.wait.resume().map((value, outcome) => ({
        id: `${index}:${outcome}`,
        label: `${next.actor.name} ${value.label}`,
        channel,
        apply: async () => step(await next.generator!.next(value)),
      }))
    }
    if (hasMicrotask || !(next.actor.initiallyEnabled?.() ?? true)) return []
    return [
      {
        id: `${index}:start`,
        label: next.actor.name,
        channel,
        apply: async () => {
          const generator = await next.actor.run()
          if (generator) {
            next.generator = generator
            step(await generator.next())
          } else step({ done: true, value: undefined })
        },
      },
    ]
  })
}

/** Breadth-first enumeration of replayable schedules. Recreate the heap for each prefix. */
export const exploreSchedules = async function (create: () => Scenario | Promise<Scenario>, signal?: AbortSignal): Promise<ScheduleRun> {
  const queue: string[][] = [[]]
  const snapshots: Snapshot[] = []
  const issues = new Set<string>()
  let cursor = 0
  while (cursor < queue.length) {
    if (signal?.aborted === true) {
      issues.add("Schedule exploration was interrupted.")
      break
    }
    if (cursor >= MAX_STATES) {
      issues.add(`Schedule exploration reached the ${MAX_STATES}-state limit.`)
      break
    }
    const prefix = queue[cursor++]!
    const trace: RaceTraceStep[] = []
    let scenario: Scenario | undefined
    try {
      scenario = await create()
      const live = scenario.actors.map<LiveActor>((actor) => ({ actor, done: false }))
      for (const id of prefix) {
        const action = enabled(live).find((a) => a.id === id)
        if (!action) throw new ModelLimit("Schedule replay diverged from the extracted model.")
        trace.push({ id: action.id, label: action.label, channel: action.channel })
        await action.apply()
      }
      const actions = enabled(live)
      if (actions.length > 0 && prefix.length >= MAX_DEPTH) issues.add(`Schedule exploration reached the ${MAX_DEPTH}-step limit.`)
      else
        for (const action of actions) {
          if (queue.length <= MAX_STATES) queue.push([...prefix, action.id])
          else issues.add(`Schedule exploration reached the ${MAX_STATES}-state limit.`)
        }
    } catch (error) {
      if (error instanceof ModelLimit) issues.add(error.message)
      else if (typeof error === "object" && error !== null && error.constructor?.name === "JsThrow") issues.add("Unhandled runtime exception escaped the modeled schedule.")
      else throw error
    }
    if (scenario && scenario.observations.length > 0) snapshots.push({ trace, observations: scenario.observations })
  }
  return { explored: cursor, snapshots, issues: [...issues] }
}

export const modelFuel = () => {
  let steps = 0
  return () => {
    if (++steps > MAX_SYNCHRONOUS_STEPS) throw new ModelLimit(`Program reached the ${MAX_SYNCHRONOUS_STEPS}-step execution limit.`)
  }
}

export const graphDigest = function (run: ScheduleRun, binding: string, code: string): string {
  return computeDigest(
    JSON.stringify({
      binding,
      traces: run.snapshots.map((s) => ({
        trace: s.trace,
        values: s.observations.filter((o) => o.code === code),
      })),
    })
  )
}

export const certify = function <C extends string>(
  out: Evidence<C>,
  run: ScheduleRun,
  obligation: Obligation & { readonly code: C },
  scope: { readonly fileName: string; readonly source: string },
  boundedLevel: ProofLevel = "bounded-model-checked"
): void {
  const { code, line, property, bound } = obligation
  const seen = new Set<string>()
  const rows = run.snapshots.flatMap(({ trace, observations }) =>
    observations.flatMap((row) => {
      const key = JSON.stringify(row)
      if (row.code !== code || seen.has(key)) return []
      seen.add(key)
      return [{ row, trace }]
    })
  )
  const first = rows.find(({ row }) => row.actual > row.limit)
  for (const issue of run.issues) incomplete(out, scope.fileName, code, line, issue)
  const level = boundedLevel
  const ruleId = `deep/concurrency/${code}`
  const subject = `${scope.fileName}:${line}`
  const group = `${subject}\u0000${ruleId}`
  if (first || run.issues.length > 0) {
    out.blocked.add(group)
    for (let i = out.proved.length - 1; i >= 0; i--) {
      const claim = out.proved[i]!
      if (claim.subject === subject && claim.property === ruleId) out.proved.splice(i, 1)
    }
    for (let i = out.receipts.length - 1; i >= 0; i--) {
      const receipt = out.receipts[i]!
      if (out.receiptSubjects.get(receipt) === group) {
        out.receiptSubjects.delete(receipt)
        out.receipts.splice(i, 1)
      }
    }
  }
  if (rows.length === 0) return
  out.checked++
  const binding = JSON.stringify([scope.fileName, scope.source, line, code, property, bound])
  const digest = graphDigest(run, binding, code)
  if (first) {
    const { row, trace } = first
    out.findings.push({
      code,
      line: row.line,
      severity: "error",
      message: row.message,
      level,
      witness: [trace.map((step) => step.label).join(" -> "), row.detail].filter(Boolean).join(" — "),
      ...(trace.length > 0 ? { trace, replayToken: encodeReplayToken({ v: 1, kind: "race", seed: 1337, trace: trace.map((s) => s.id) }) } : {}),
    })
  } else if (!out.blocked.has(group)) {
    const receipt = mintEngineReceipt({ ruleId, engine: "model-checker", status: "checked", queryDigest: digest, assertionCount: rows.length })
    out.receiptSubjects.set(receipt, group)
    out.receipts.push(receipt)
    out.proved.push({ ruleId, receipt, subject, property: ruleId, level, detail: `${property}. ${bound}. ${rows.length} reached observation(s).` })
  }
}
