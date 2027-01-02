import { bindEntry, finishScope, INTERRUPTED, limitConcurrency, push, spawnFiber, SUCCESS, type Frame, type MachineState, type Task, type Transition } from "./machine-types"

export const evaluateFrame = (state: MachineState, task: Task, frame: Frame): readonly Transition[] => {
  switch (frame.control) {
    case "gen":
      if (task.exit?.kind === "returned") task.exit = null
      return [{ state }]
    case "resume-environment":
      task.environment = frame.environment
      if (frame.capturesExit) task.exit = null
      return [{ state }]
    case "ensure":
      if (!frame.onlyInterrupt || task.exit?.kind === "interrupted") {
        push(task, ...frame.finalizer, { control: "resume", outcome: task.exit, interruptible: task.interruptible })
        task.exit = null
        task.interruptible = false
      }
      return [{ state }]
    case "resume":
      // A finalizer defect/failure also makes the enclosing use fail.
      if (task.exit === null || task.exit.kind === "returned") task.exit = frame.outcome
      if (frame.environment !== undefined) task.environment = frame.environment
      task.interruptible = frame.interruptible
      return [{ state }]
    case "recover": {
      const error = task.exit
      if (error?.kind === "failed") {
        if (error.unresolvedExternalError !== undefined) {
          const catchAll = frame.handlers.find((h) => h.tag === undefined)
          if (catchAll !== undefined) {
            task.exit = null
            push(task, ...catchAll.steps)
            return [{ state }]
          }
          return [{ state, unknown: `Cannot decide tagged recovery for unresolved error ${error.unresolvedExternalError}.` }]
        }
        const handler = frame.handlers.find((h) => h.tag === error.tag || h.tag === undefined)
        if (handler !== undefined) {
          task.exit = null
          push(task, ...handler.steps)
        }
      }
      return [{ state }]
    }
    case "register":
      if (task.exit === null) {
        bindEntry(state.finalizers, frame.scope, [...(state.finalizers[frame.scope] ?? []), { steps: frame.finalizer, environment: task.environment }])
      }
      task.interruptible = frame.interruptible
      return [{ state }]
    case "scope": {
      const active = finishScope(state, task, frame.scope)
      if (active.length > 0) {
        if (active.every((child) => child.interrupted)) return []
        for (const child of active) child.interrupted = true
        push(task, frame)
        return [{ state, yielded: true }]
      }
      const registered = state.finalizers[frame.scope] ?? []
      const next = registered.at(-1)
      if (next === undefined) {
        delete state.finalizers[frame.scope]
        task.environment = { ...task.environment, services: frame.environment.services, ...scopeField(frame.environment) }
        return [{ state }]
      }
      bindEntry(state.finalizers, frame.scope, registered.slice(0, -1))
      push(task, ...next.steps, { control: "resume", outcome: task.exit, interruptible: task.interruptible, environment: task.environment }, frame)
      task.environment = next.environment
      task.exit = null
      task.interruptible = false
      return [{ state }]
    }
    case "provided":
      if (task.exit === null) {
        task.environment = { ...task.environment, services: [...new Set([...frame.environment.services, ...frame.services])], ...scopeField(frame.environment) }
        push(task, ...frame.inner)
      }
      return [{ state }]
    case "restore":
      task.environment = { ...task.environment, services: frame.fields.services, ...scopeField(frame.fields) }
      return [{ state }]
    case "release-permits": {
      const semaphore = state.handles[frame.id]
      if (semaphore?.kind !== "semaphore") return [{ state, unknown: "Lost the semaphore handle during release." }]
      bindEntry(state.handles, frame.id, { ...semaphore, used: semaphore.used - frame.amount })
      return [{ state }]
    }
    case "wait-children":
      return waitForGroup(state, task, frame)
    case "waiting-fiber": {
      const child = state.tasks.find((entry) => entry.id === frame.task)
      if (child === undefined) return [{ state, unknown: "Fiber handle does not resolve to a task." }]
      if (!child.done) return []
      if (task.exit === null && frame.propagate && child.exit?.kind !== "succeeded") task.exit = child.exit
      return [{ state }]
    }
    case "stream-wait":
      if (task.exit !== null) return [{ state }]
      if (frame.repeat !== undefined) return [{ state, unknown: "Unbounded stream iteration repeats source-dependent effects." }]
      return []
  }
}

const scopeField = (environment: Pick<Task["environment"], "scope">): { readonly scope?: number } => ({ scope: environment.scope }) as { readonly scope?: number }

const waitForGroup = (state: MachineState, task: Task, frame: Extract<Frame, { control: "wait-children" }>): readonly Transition[] => {
  const children = state.tasks.filter((entry) => frame.children.includes(entry.id))
  const active = children.filter((entry) => !entry.done)
  const completed = children.filter((entry) => entry.done).sort((a, b) => (a.finishedAt ?? 0) - (b.finishedAt ?? 0))
  const firstError = completed.find((entry) => entry.exit?.kind === "failed" || entry.exit?.kind === "interrupted")
  const success = completed.find((entry) => entry.exit?.kind === "succeeded")
  const winner = frame.mode === "race-first" ? completed[0] : frame.mode === "race" ? (success ?? (active.length === 0 ? firstError : undefined)) : undefined
  const allFailure = frame.mode === "all" ? firstError : frame.mode === "switch" ? completed.find((entry) => entry.exit?.kind === "failed") : undefined
  if (task.exit !== null || winner !== undefined || allFailure !== undefined) {
    const outcome = task.exit ?? winner?.exit ?? allFailure?.exit ?? INTERRUPTED
    if (active.length > 0) {
      if (active.every((child) => child.interrupted)) return []
      for (const child of active) child.interrupted = true
      task.exit = outcome
      push(task, frame)
      return [{ state, yielded: true }]
    }
    task.exit = outcome.kind === "succeeded" ? null : outcome
    return [{ state }]
  }
  const slots = limitConcurrency(frame.concurrency, active.length + frame.remaining.length) - active.length
  if (frame.mode === "switch" && frame.remaining.length > 0 && slots <= 0) {
    const oldest = active[0]
    if (oldest === undefined || oldest.interrupted) return []
    oldest.interrupted = true
    push(task, frame)
    return [{ state, yielded: true }]
  }
  if (slots > 0 && frame.remaining.length > 0) {
    const started = frame.remaining.slice(0, slots).map((steps) => spawnFiber(state, task, steps, { task: task.id }).id)
    push(task, { ...frame, remaining: frame.remaining.slice(slots), children: [...active.map((child) => child.id), ...started] })
    return [{ state, yielded: false }]
  }
  if (active.length > 0) return []
  task.exit = firstError?.exit ?? SUCCESS
  if (task.exit.kind === "succeeded") task.exit = null
  return [{ state }]
}
