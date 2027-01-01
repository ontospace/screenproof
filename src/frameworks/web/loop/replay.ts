import type { TaskSource } from "./model"
import type { CauseNode, TimerJob, Transition } from "./scheduler-model"
import { timerDelay, type ClockReplay } from "./time"

interface Queued {
  readonly key: string
  readonly source: TaskSource
  readonly queue: string
  readonly parallel: boolean
  readonly parents: readonly number[]
  readonly timer?: TimerJob
}

const hasTimer = (timer: unknown): timer is TimerJob => {
  if (timer === null || typeof timer !== "object") return false
  return ["id", "start", "minimum", "nesting", "requested"].every((field) => Number.isSafeInteger((timer as Record<string, unknown>)[field]))
}

/** Replay the relevant host invariants independently of queue selection.
 * The source evaluator is also rerun for each emitted witness.
 */
export const validateReplay = (trace: readonly Transition[], causes: readonly CauseNode[], clock: ClockReplay): boolean => {
  const { timestamps, ticks, ticksPerMillisecond } = clock
  if (causes.some((cause, index) => cause.registrar >= index || cause.settler >= index || cause.registrar < -1 || cause.settler < -1)) return false
  if (ticks.some((tick, index) => !Number.isSafeInteger(tick) || tick / ticksPerMillisecond !== timestamps[index] || (index > 0 && tick < ticks[index - 1]!))) return false
  if (clock.constraints.some(({ left, right, maxTicks }) => ticks[left] === undefined || ticks[right] === undefined || ticks[left]! - ticks[right]! > maxTicks)) return false
  const ready = new Map<string, Queued>()
  for (const [index, step] of trace.entries()) {
    if (step.step !== index || (step.cause !== undefined && causes[step.cause] === undefined)) return false
    const detail = step.detail
    if (step.operation.startsWith("queue ") && detail !== undefined) {
      const { job, source, queue, parallel, parents, timer } = detail
      if (typeof job !== "string" || typeof source !== "string" || typeof queue !== "string" || typeof parallel !== "boolean" || !Array.isArray(parents) || ready.has(job))
        return false
      if (timer !== undefined && !hasTimer(timer)) return false
      ready.set(job, { key: job, source: source as TaskSource, queue, parallel, parents, ...(timer === undefined ? {} : { timer }) })
    }
    if (!step.operation.startsWith("start ")) continue
    const job = step.task === undefined ? undefined : ready.get(step.task)
    if (job === undefined || step.source !== job.source || step.cause === undefined) return false
    const cause = causes[step.cause]!
    if (cause.registrar !== job.parents[0] || cause.settler !== job.parents[1]) return false
    for (const prior of ready.values()) {
      if (prior.key === job.key) break
      if (prior.source === "Microtask" && job.source !== "Microtask") return false
      if (prior.queue === job.queue && !job.parallel) return false
      if (prior.timer !== undefined && job.timer !== undefined && prior.timer.minimum <= job.timer.minimum) return false
    }
    if (job.source !== "Microtask" && [...ready.values()].some((pending) => pending.source === "Microtask")) return false
    if (job.timer !== undefined) {
      const timer = job.timer
      if (step.time === undefined || timer.minimum !== timerDelay(timer.requested, timer.nesting)) return false
      if (timestamps[step.time]! - timestamps[timer.start]! < timer.minimum) return false
    }
    ready.delete(job.key)
  }
  return true
}
