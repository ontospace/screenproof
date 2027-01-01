import { runTask } from "../../react/lifecycle"
import { fork, type Outcome, type RunState, type Value } from "../../react/model"
import { activeDeferred } from "../../react/resources"

export interface AsyncPaths {
  readonly outcomes: readonly Outcome<Value>[]
  readonly incomplete: boolean
}

const ASYNC_STEPS = 12
const ASYNC_PATHS = 128

/** Enumerate causal continuation schedules created by the evaluated entry action. */
export const exploreAsync = async (origin: Outcome<Value>, before: RunState, signal: AbortSignal | undefined): Promise<AsyncPaths> => {
  const originTasks = new Set(before.deferred)
  const outcomes: Outcome<Value>[] = []
  let incomplete = false
  let fuel = ASYNC_PATHS
  const visit = async (current: Outcome<Value>, steps: number): Promise<void> => {
    if (signal?.aborted === true || fuel-- <= 0) {
      incomplete = true
      return
    }
    const work = current.state.deferred.filter((task) => task.causal && !originTasks.has(task))
    const ready = work.filter((task) => activeDeferred(current.state, task))
    if (steps >= ASYNC_STEPS || ready.length === 0 || current.kind !== "done") {
      if (work.length > 0 && current.kind === "done") incomplete = true
      outcomes.push(current)
      return
    }
    for (const task of ready) {
      const results = await runTask(fork(current.state), task, "callback")
      if (results.length === 0) incomplete = true
      for (const next of results) await visit(next, steps + 1)
    }
  }
  await visit(origin, 0)
  return { outcomes, incomplete }
}

export const ASYNC_BOUND = `${ASYNC_STEPS} continuations and ${ASYNC_PATHS} schedule prefixes`
