import {
  table,
  copyMachine,
  INTERRUPTED,
  rootEnvironment,
  SUCCESS,
  type EffectCheck,
  type MachineState,
  type Problem,
  type Task,
  type Transition,
  type Work,
} from "./machine-types"
import { computeDigest } from "../../receipt"
import { isRunPath } from "./extract-helpers"
import { visitEffectSteps, type EffectGuard, type EffectPipeline, type EffectStep } from "./ir"
import { evaluateFrame } from "./machine-frames"
import { evaluateStep } from "./machine-steps"
import { modeledEntry } from "./stream-model"

const MAX_STATES = 12_000
const MAX_INPUTS = 8
const MAX_TRACE = 220
const MAX_TASKS = 32

export interface EffectWitness extends Problem {
  readonly trace: readonly string[]
  readonly payload: Readonly<Record<string, boolean>>
}

export interface EffectModelReport {
  readonly checks: readonly EffectCheck[]
  readonly counterexamples: readonly EffectWitness[]
  readonly incomplete: readonly string[]
  readonly states: number
  readonly digest: string
}

const stepChecks = (step: EffectStep): readonly EffectCheck[] => {
  switch (step.kind) {
    case "fork":
      return step.scoped ? ["scope-ownership", "fiber-cleanup"] : ["fiber-cleanup"]
    case "interrupt":
    case "join":
      return ["fiber-cleanup"]
    case "resource":
    case "ensuring":
    case "onInterrupt":
      return ["resource-release"]
    case "scopeGet":
      return ["scope-ownership"]
    case "acquireRelease":
    case "addFinalizer":
      return ["scope-ownership", "resource-release"]
    case "queueMake":
      return ["queue-bounded"]
    case "queueOp":
      return ["queue-progress"]
    case "deferredOp":
      return step.action === "await" ? ["deferred-progress"] : []
    case "semaphoreWithPermits":
      return ["semaphore-progress"]
    case "refOp":
      return ["ref-atomicity"]
    case "fail":
    case "recover":
      return ["errors-handled"]
    case "serviceRequire":
      return ["services-provided"]
    case "streamSource":
      return ["stream-guard"]
    case "streamBuffer":
      return ["stream-buffer"]
    case "switchMap":
    case "flatMap":
    case "map":
      return ["stream-concurrency"]
    default:
      return []
  }
}

const guardInputs = (guard: EffectGuard, inputs: Set<string>): void => {
  if (guard.kind === "input") inputs.add(guard.name)
  else if (guard.kind === "not") guardInputs(guard.operand, inputs)
  else if (guard.kind === "and" || guard.kind === "or") {
    guardInputs(guard.left, inputs)
    guardInputs(guard.right, inputs)
  }
}

const initialGuardSets = (steps: readonly EffectStep[]): readonly Readonly<Record<string, boolean>>[] | undefined => {
  const inputs = new Set<string>()
  visitEffectSteps(steps, (step) => {
    if (step.kind === "branch" && step.guard !== undefined) guardInputs(step.guard, inputs)
  })
  if (inputs.size > MAX_INPUTS) return undefined
  return [...inputs].reduce<Readonly<Record<string, boolean>>[]>(
    (sets, name) =>
      sets.flatMap((set) => [
        { ...set, [name]: false },
        { ...set, [name]: true },
      ]),
    [{}]
  )
}

const initialize = (steps: readonly EffectStep[], hasRunBoundary: boolean, guards: Readonly<Record<string, boolean>>): MachineState => ({
  tasks: [{ id: 0, environment: rootEnvironment(hasRunBoundary), work: steps, exit: null, done: false, interrupted: false, interruptible: true }],
  handles: table(),
  finalizers: table(),
  resources: table(),
  guards,
  next: 1,
  trace: [],
  yielded: true,
  hypothetical: false,
  streamInterruptionObserved: false,
})

const terminateFiber = (state: MachineState, task: Task): readonly Transition[] => {
  const children = state.tasks.filter((candidate) => !candidate.done && candidate.owner !== undefined && "task" in candidate.owner && candidate.owner.task === task.id)
  if (children.length !== 0) {
    if (children.every((child) => child.interrupted)) return []
    for (const child of children) child.interrupted = true
    return [{ state, yielded: true }]
  }
  task.done = true
  task.finishedAt = state.trace.length
  task.exit = task.exit?.kind === "returned" ? SUCCESS : (task.exit ?? SUCCESS)
  return [{ state, yielded: true }]
}

const move = (original: MachineState, taskId: number): { readonly work?: Work; readonly transitions: readonly Transition[] } => {
  const state = copyMachine(original)
  const task = state.tasks.find((candidate) => candidate.id === taskId)!
  const nextItem = task.work[0]
  const registering = nextItem !== undefined && "control" in nextItem && nextItem.control === "register"
  if (task.interrupted && task.interruptible && task.exit?.kind !== "interrupted" && !registering) {
    task.exit = INTERRUPTED
    task.interrupted = false
  }
  const [item, ...more] = task.work
  if (item === undefined) return { transitions: terminateFiber(state, task) }
  task.work = more
  if ("control" in item) return { work: item, transitions: evaluateFrame(state, task, item) }
  if (task.exit !== null) return { work: item, transitions: [{ state }] }
  return { work: item, transitions: evaluateStep(state, task, item) }
}

const taskWork = (task: Task): Work | undefined => task.work[0]

const describeMove = (id: number, work: Work | undefined, state: MachineState): string => {
  if (work === undefined) return `fiber ${id}: exit ${state.tasks.find((t) => t.id === id)?.exit?.kind ?? "succeeded"}`
  if ("control" in work) return `fiber ${id}: ${work.control}`
  const task = state.tasks.find((t) => t.id === id)
  const cond = work.kind === "branch" && work.guard !== undefined ? " (branch)" : work.kind === "serviceRequire" ? ` "${work.service}"` : ""
  return `fiber ${id}, line ${work.line}: ${work.op}${cond}${task?.exit !== null && task?.exit !== undefined && work.kind !== "fail" ? ` [${task.exit.kind}]` : ""}`
}

const blockedCheck = (task: Task): Problem | undefined => {
  const first = taskWork(task)
  if (first === undefined || "control" in first) return undefined
  if (first.kind === "deferredOp" && first.action === "await")
    return { check: "deferred-progress", line: first.line, message: "Deferred.await blocks with no runnable fiber able to complete it." }
  if (first.kind === "queueOp") return { check: "queue-progress", line: first.line, message: `Queue.${first.action} blocks with no runnable producer or consumer.` }
  if (first.kind === "semaphoreWithPermits")
    return { check: "semaphore-progress", line: first.line, message: "Permit acquisition blocks with no runnable holder able to release its permit." }
  return undefined
}

const stateKey = ({ tasks, handles, finalizers, resources, guards, next, previous, yielded, hypothetical, streamInterruptionObserved }: MachineState): string =>
  JSON.stringify({ tasks, handles, finalizers, resources, guards, next, previous, yielded, hypothetical, streamInterruptionObserved })

const singleFailBody = (steps: readonly EffectStep[]): Extract<EffectStep, { kind: "fail" }> | undefined => {
  const live = steps.filter((step) => step.kind !== "return")
  if (live.length !== 1) return undefined
  const only = live[0]!
  if (only.kind === "fail") return only
  return only.kind === "gen" ? singleFailBody(only.inner) : undefined
}

export const runEffectModel = (pipeline: EffectPipeline, options: { readonly timeoutMs?: number; readonly signal?: AbortSignal } = {}): EffectModelReport => {
  const started = Date.now()
  const entry = modeledEntry(pipeline)
  const guardSets = initialGuardSets(entry)
  let explicitRunner = false
  visitEffectSteps(entry, (step) => {
    explicitRunner ||= step.kind === "gen" && isRunPath(step.op)
  })
  const pending = (guardSets ?? []).map((guards) => initialize(entry, pipeline.hasRunBoundary && !explicitRunner, guards))
  const visited = new Set<string>()
  const checks = new Set<EffectCheck>()
  visitEffectSteps(pipeline.steps, (step) => {
    if (step.kind === "streamSource") checks.add("stream-guard")
  })
  const problems = new Map<EffectCheck, EffectWitness>()
  const incomplete = new Set<string>()
  const errorHelperFail = pipeline.isErrorHelper === true && !pipeline.hasRunBoundary ? singleFailBody(entry) : undefined
  if (guardSets === undefined) incomplete.add(`Branch analysis exceeds ${MAX_INPUTS} independent Boolean inputs.`)
  const record = (state: MachineState, problem: Problem): void => {
    if (state.hypothetical) {
      incomplete.add(`${problem.message} A witness requires an operator-boundary scheduler switch with no established cooperative suspension.`)
      return
    }
    if (!problems.has(problem.check)) problems.set(problem.check, { ...problem, trace: state.trace, payload: state.guards })
  }
  while (pending.length > 0) {
    if (options.signal?.aborted === true || (options.timeoutMs !== undefined && Date.now() - started >= options.timeoutMs)) {
      incomplete.add("Effect model checking was cancelled or reached its deadline.")
      break
    }
    if (visited.size >= MAX_STATES) {
      incomplete.add(`Effect model checking exceeded ${MAX_STATES} distinct states.`)
      break
    }
    const state = pending.pop()!
    if (state.trace.length >= MAX_TRACE || state.tasks.length > MAX_TASKS) {
      incomplete.add(`Effect execution exceeded ${MAX_TRACE} transitions or ${MAX_TASKS} fibers.`)
      continue
    }
    const key = stateKey(state)
    if (visited.has(key)) continue
    visited.add(key)
    const root = state.tasks[0]!
    if (root.done) {
      if (root.exit?.kind === "failed") {
        if (errorHelperFail?.tag !== undefined) {
          checks.delete("errors-handled")
        } else if (errorHelperFail?.unresolvedExternalError !== undefined) {
          checks.delete("errors-handled")
          incomplete.add(`Error class definition for ${errorHelperFail.unresolvedExternalError} is unavailable to resolve _tag.`)
        } else if (root.exit.unresolvedExternalError !== undefined) {
          incomplete.add(`Error tag for ${root.exit.unresolvedExternalError} is unavailable to determine whether the failure is handled.`)
        } else {
          checks.add("errors-handled")
          record(state, { check: "errors-handled", line: pipeline.line, message: `Typed failure ${root.exit.tag} escapes the Effect.` })
        }
      }
      for (const [resource, count] of Object.entries(state.resources)) {
        if (count > 0) record(state, { check: "resource-release", line: pipeline.line, message: `Resource "${resource}" remains open after the Effect exits.` })
      }
      const daemon = state.tasks.find((task) => task.daemon === true && !task.done)
      if (daemon !== undefined)
        record(state, { check: "fiber-cleanup", line: daemon.startLine ?? pipeline.line, message: "The Effect exits while its detached fiber is still live." })
      continue
    }
    const moves = state.tasks.filter((task) => !task.done).map((task) => ({ id: task.id, ...move(state, task.id) }))
    const runnable = moves.filter((m) => m.transitions.length > 0)
    if (runnable.length === 0) {
      if (
        state.tasks.some((task) => {
          const work = taskWork(task)
          return work !== undefined && !("control" in work) && work.kind === "streamAwait"
        }) &&
        !state.streamInterruptionObserved
      ) {
        // Model closing the stream consumer while its upstream is waiting for external input.
        const closed = copyMachine(state)
        closed.streamInterruptionObserved = true
        closed.tasks[0]!.interrupted = true
        closed.trace = [...state.trace, "stream consumer: request interruption while awaiting input"]
        closed.yielded = true
        pending.push(closed)
      } else {
        for (const task of state.tasks.filter((t) => !t.done)) {
          const problem = blockedCheck(task)
          if (problem !== undefined) {
            checks.add(problem.check)
            record({ ...state, trace: [...state.trace, `fiber ${task.id}: blocked`] }, problem)
          }
        }
      }
      continue
    }
    const previousCanRun = state.previous !== undefined && runnable.some((m) => m.id === state.previous)
    for (const { id, work, transitions } of runnable) {
      const task = state.tasks.find((candidate) => candidate.id === id)!
      if (work !== undefined && !("control" in work) && task.exit === null && !(task.interrupted && task.interruptible)) {
        for (const check of stepChecks(work)) if (check !== "services-provided" || task.environment.runtime) checks.add(check)
      }
      for (const transition of transitions) {
        const next = transition.state
        next.previous = id
        next.yielded = transition.yielded === true
        next.hypothetical ||= previousCanRun && state.previous !== id && !state.yielded
        next.trace = [...state.trace, describeMove(id, work, next)]
        if (transition.unknown !== undefined) incomplete.add(transition.unknown)
        else if (transition.problem !== undefined) {
          checks.add(transition.problem.check)
          record(next, transition.problem)
          if (transition.continueAfterProblem === true) pending.push(next)
        } else pending.push(next)
      }
    }
  }
  return {
    checks: [...checks],
    counterexamples: [...problems.values()],
    incomplete: [...incomplete],
    states: visited.size,
    digest: computeDigest(JSON.stringify([pipeline.file, pipeline.line, pipeline.id, entry, MAX_STATES, MAX_TRACE, MAX_TASKS])),
  }
}
