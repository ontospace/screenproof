import { verifyAriaLiveTrace, type AriaLivePolicy, type AriaLiveReport } from "../../check/aria-live"
import { findPathWitness } from "../../verify/react/evidence"
import { withTask } from "../../verify/react/lifecycle"
import { fork, type Deferred, type RunState, type Value } from "../../verify/react/model"
import { activeDeferred } from "../../verify/react/resources"
import { concrete, hasOpaque } from "../../verify/react/values"
import { registeredEvent } from "../../verify/react/host-events"
import { isCallable, withHostEvent } from "../../verify/deep/react-tree/commit-runtime"
import { runEffects, tick, type FeedbackState } from "../../verify/deep/react-tree/feedback-schedule"
import { type RootEnvironment, type TreePath } from "../../verify/deep/react-tree/runtime"
import { empty, observe, type Observation } from "./frame"

interface Schedule {
  readonly view: FeedbackState
  readonly observation: Observation
  readonly now: number
  readonly steps: number
  readonly turns: number
  readonly interaction?: string
  readonly deadlines: ReadonlyMap<Deferred, Deadline>
  readonly nesting: number
}
interface Deadline {
  readonly time: number
  readonly nesting: number
  readonly interval: boolean
}
export interface Budget {
  left: number
  deadline: number
  signal?: AbortSignal
}
export interface Sample {
  readonly trace: Observation
  readonly report: AriaLiveReport
  readonly inputs: string
  readonly interaction?: string
}
export const timerBound = 12
const delay = (arg: Value | undefined) => {
  if (!arg) return 0
  const raw = concrete(arg)
  if (raw.kind !== "literal" || typeof raw.value === "bigint") return
  // Web IDL long uses modulo 2^32 followed by signed interpretation.
  return Math.max(0, Number(raw.value) | 0)
}

const queueOf = (s: Schedule) => {
  const state = s.view.state
  const deadlines = new Map<Deferred, Deadline>()
  let selected: Deferred | undefined, at: Deadline | undefined
  for (const task of state.deferred) {
    if (!task.causal || !activeDeferred(state, task)) continue
    const r = task.resource ? state.resources.get(task.resource) : undefined
    let due = s.deadlines.get(task)
    if (!due) {
      if (r?.api === "setTimeout" || r?.api === "setInterval") {
        const ms = delay(r.args[1])
        if (ms === undefined) return
        due = { time: s.now + (s.nesting > 5 ? Math.max(ms, 4) : ms), nesting: s.nesting + 1, interval: r.api === "setInterval" }
      } else if (task.description === "queueMicrotask") {
        due = { time: s.now, nesting: 0, interval: false }
      } else return
    }
    deadlines.set(task, due)
    if (!at || due.time < at.time || (due.time === at.time && !due.nesting && at.nesting)) {
      selected = task
      at = due
    }
  }
  return { selected, at, deadlines }
}

const issues = (s: RunState) => {
  for (const gap of s.gaps.values()) return gap.reason
  for (const choice of s.choices.values()) if (hasOpaque(choice.test)) return "A path depends on an unresolved value."
  return undefined
}

export const schedules = async (origin: RootEnvironment, tree: TreePath, policy: AriaLivePolicy, budget: Budget) => {
  const samples: Sample[] = [],
    gaps = new Set<string>(),
    sites = new Set<string>()
  const frame = observe(tree, empty(), 0)
  const pending: Schedule[] = []
  for (const start of await runEffects(tree, new Map())) {
    if (start.kind !== "done") {
      gaps.add("A mounted effect did not settle.")
      continue
    }
    pending.push({ view: start.value, observation: frame, now: 0, steps: 0, turns: 0, deadlines: new Map(), nesting: 0 })
  }
  const record = (s: Schedule) => {
    const trace = s.observation
    if (!trace.events.length) return
    const report = verifyAriaLiveTrace(trace.events, policy)
    if (report.inconclusive) {
      gaps.add(report.reason ?? "The clock policy is unresolved.")
      return
    }
    const model = report.findings.length ? findPathWitness(s.view.state.choices.values()) : undefined
    if (!model && report.findings.length) {
      gaps.add("No concrete input reproduced the path to a live-region update.")
      return
    }
    samples.push({ trace, report, inputs: model?.inputs ?? "", ...(s.interaction ? { interaction: s.interaction } : {}) })
  }
  while (pending.length) {
    const s = pending.pop()!
    for (const site of s.observation.sites.values()) sites.add(site)
    if (--budget.left < 0 || budget.signal?.aborted || globalThis.performance.now() > budget.deadline) {
      gaps.add("The live-region exploration budget expired.")
      break
    }
    const state = s.view.state
    const reason = s.observation.issues[0] ?? issues(state)
    if (reason) {
      gaps.add(reason)
      continue
    }
    if (s.steps > 64) {
      gaps.add("The effect cascade did not settle within 64 application steps.")
      continue
    }
    if (state.updates.length) {
      for (const outcome of await tick(origin, s.view)) {
        if (outcome.kind !== "done" || !outcome.value.next) {
          gaps.add("A state update did not commit.")
          continue
        }
        const next = outcome.value.next
        pending.push({ ...s, steps: s.steps + 1, view: next, observation: observe(next.tree, s.observation, s.now) })
      }
      continue
    }
    const tasks = queueOf(s)
    if (!tasks) {
      record(s)
      gaps.add("An external task or timer lacks a modeled deadline.")
      continue
    }
    const { selected, at, deadlines } = tasks
    if (!selected || !at) {
      record(s)
      if (!s.interaction) {
        // A single dispatch after a quiescent mount. Keep the preceding
        // announcements outside every configured policy window.
        const pause = Math.max(policy.windowMs ?? 1000, policy.dedupeWindowMs ?? 1000, policy.minPreMountLeadMs ?? 16, policy.minPostAnnouncePersistMs ?? 50)
        for (const h of s.view.tree.hosts)
          for (const [name, cb] of h.node.props) {
            if (!registeredEvent(h.node, name) || !isCallable(cb)) continue
            for (const action of await withHostEvent(h, name, cb, state)) {
              if (action.kind !== "done") {
                gaps.add("An event callback did not finish.")
                continue
              }
              pending.push({ ...s, view: { ...s.view, state: action.state }, now: s.now + pause, interaction: h.node.tag + "." + name, steps: s.steps + 1, nesting: 0 })
            }
          }
      }
      continue
    }
    if (s.turns >= timerBound) {
      record(s)
      continue
    }
    deadlines.delete(selected)
    for (const outcome of await withTask(fork(state), selected, "callback")) {
      if (outcome.kind !== "done") {
        gaps.add("A callback did not return normally.")
        continue
      }
      if (at.interval && activeDeferred(outcome.state, selected)) outcome.state.deferred.push(selected)
      pending.push({ ...s, steps: s.steps + 1, turns: s.turns + 1, now: at.time, deadlines, nesting: at.nesting, view: { ...s.view, state: outcome.state } })
    }
  }
  return { samples, gaps, sites }
}
