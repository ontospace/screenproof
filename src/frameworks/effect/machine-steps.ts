import { isRunPath } from "./extract-helpers"
import type { EffectGuard, EffectStep } from "./ir"
import {
  bindEntry,
  copyMachine,
  INTERRUPTED,
  limitConcurrency,
  push,
  RETURNED,
  spawnFiber,
  SUCCESS,
  UNTAGGED,
  type EffectCheck,
  type Handle,
  type MachineState,
  type Task,
  type Transition,
} from "./machine-types"
import { materializeStream } from "./stream-model"

export const guardValue = (guard: EffectGuard, bindings: Readonly<Record<string, boolean>>): boolean => {
  switch (guard.kind) {
    case "literal":
      return guard.value
    case "input":
      return bindings[guard.name] === true
    case "not":
      return !guardValue(guard.operand, bindings)
    case "or":
      return guardValue(guard.left, bindings) || guardValue(guard.right, bindings)
    case "and":
      return guardValue(guard.left, bindings) && guardValue(guard.right, bindings)
  }
}

const allocate = (state: MachineState, task: Task, handle: Handle, name: string | undefined): void => {
  const id = state.next++
  bindEntry(state.handles, id, handle)
  if (name !== undefined) bindEntry(task.environment.handles, name, id)
}

const lookup = (state: MachineState, task: Task, name: string | undefined): [number, Handle | undefined] => {
  const id = name !== undefined ? task.environment.handles[name] : undefined
  return [id ?? -1, id !== undefined ? state.handles[id] : undefined]
}

const withScope = (state: MachineState, task: Task, provide = true): number => {
  const scope = state.next++
  bindEntry(state.finalizers, scope, [])
  if (provide) task.environment = { ...task.environment, scope }
  return scope
}

export const evaluateStep = (state: MachineState, task: Task, step: EffectStep): readonly Transition[] => {
  const next = (yielded?: boolean): readonly Transition[] => [{ state, ...(yielded !== undefined ? { yielded } : {}) }]
  const problem = (check: EffectCheck, message: string, subject?: string, continueAfterProblem = false): readonly Transition[] => [
    {
      state,
      continueAfterProblem,
      problem: { check, message, line: step.line, ...(step.file !== undefined ? { file: step.file } : {}), ...(subject !== undefined ? { subject } : {}) },
    },
  ]
  const unknown = (reason: string): readonly Transition[] => [{ state, unknown: `Line ${step.line}: ${reason}.` }]
  switch (step.kind) {
    case "effectValue":
      return next(step.op === "Effect.yieldNow")
    case "unknown":
      return unknown(step.op)
    case "gen":
      if (isRunPath(step.op)) {
        if (task.id !== 0 || task.environment.runtime) return unknown("an embedded independent runtime")
        const environment = task.environment
        task.environment = { ...task.environment, services: [], runtime: true }
        push(
          task,
          ...step.inner,
          { control: "gen" },
          { control: "resume-environment", environment, capturesExit: step.op === "Effect.runPromiseExit" || step.op === "Effect.runSyncExit" }
        )
      } else push(task, ...step.inner, { control: "gen" })
      return next()
    case "return":
      task.exit = RETURNED
      return next()
    case "fail":
      task.exit = {
        kind: "failed",
        tag: step.tag ?? UNTAGGED,
        ...(step.unresolvedExternalError !== undefined ? { unresolvedExternalError: step.unresolvedExternalError } : {}),
      }
      return next()
    case "selfInterrupt":
      task.exit = INTERRUPTED
      return next()
    case "never":
      return []
    case "streamAwait":
      return []
    case "branch":
      if (step.guard === undefined) return unknown("unsupported branch predicate")
      push(task, ...(guardValue(step.guard, state.guards) ? step.thenSteps : step.elseSteps))
      return next()
    case "choice":
      return step.alternatives.map((steps) => {
        const alt = copyMachine(state)
        push(
          alt.tasks.find((entry) => entry.id === task.id)!,
          ...steps
        )
        return { state: alt }
      })
    case "scoped": {
      const environment = task.environment
      const scope = withScope(state, task, step.scopeTarget === undefined)
      if (step.scopeTarget !== undefined) allocate(state, task, { kind: "scope", id: scope }, step.scopeTarget)
      push(task, ...step.inner, { control: "scope", scope, environment })
      return next()
    }
    case "scopeGet": {
      const scope = task.environment.scope
      if (scope === undefined)
        return task.environment.runtime
          ? problem("scope-ownership", "Effect.scope requires an open Scope at this runtime boundary.")
          : unknown("Effect.scope requires a caller-supplied Scope")
      allocate(state, task, { kind: "scope", id: scope }, step.target)
      return next()
    }
    case "acquireRelease":
    case "addFinalizer": {
      const explicit = step.kind === "addFinalizer" ? step.scopeHandle : undefined
      const [, handle] = lookup(state, task, explicit)
      if (explicit !== undefined && handle?.kind !== "scope") return unknown("unresolved explicit finalizer Scope")
      const scope = handle?.kind === "scope" ? handle.id : task.environment.scope
      if (scope === undefined)
        return task.environment.runtime
          ? problem("scope-ownership", `${step.op} requires a Scope at this runtime boundary.`)
          : unknown(`${step.op} requires a caller-supplied Scope`)
      const finalizer = step.kind === "acquireRelease" ? step.release : step.finalizer
      if (finalizer === undefined) return unknown("acquisition or finalizer body is absent")
      const interruptible = task.interruptible
      if (step.kind !== "acquireRelease" || step.interruptibleAcquire !== true) task.interruptible = false
      if (state.finalizers[scope] === undefined) {
        push(task, ...finalizer, { control: "resume", outcome: task.exit, interruptible })
      } else {
        push(task, ...(step.kind === "acquireRelease" ? (step.acquire ?? []) : []), { control: "register", scope, finalizer, interruptible })
      }
      return next()
    }
    case "ensuring":
    case "onInterrupt":
      if (step.finalizer === undefined || step.inner === undefined) return unknown("finalization requires the actual body and finalizer Effects")
      push(task, ...step.inner, { control: "ensure", finalizer: step.finalizer, onlyInterrupt: step.kind === "onInterrupt" })
      return next()
    case "resource": {
      // A DOM EventTarget registers a given event / listener / capture at most once.
      if (step.action === "open") bindEntry(state.resources, step.resource, step.op.includes("EventTarget.") ? 1 : (state.resources[step.resource] ?? 0) + 1)
      else {
        const count = (state.resources[step.resource] ?? 0) - 1
        if (count <= 0) delete state.resources[step.resource]
        else bindEntry(state.resources, step.resource, count)
      }
      return next()
    }
    case "provide": {
      const environment = task.environment
      const scope = withScope(state, task)
      push(task, ...step.layer.steps, { control: "provided", services: step.layer.provides, inner: step.inner, environment }, { control: "scope", scope, environment })
      return next()
    }
    case "serviceRequire":
      if (task.environment.services.includes(step.service) || !task.environment.runtime) return next()
      return problem("services-provided", `No provider for service "${step.service}" reaches this lookup at the runtime boundary.`, step.service)
    case "serviceProvide":
      return unknown("provider has no lexical Effect body")
    case "fork": {
      if (step.inner === undefined) return unknown("fork body is absent")
      const [, supplied] = lookup(state, task, step.scopeHandle)
      if (step.scopeHandle !== undefined && supplied?.kind !== "scope") return unknown("forkIn scope reference has no resolved allocation")
      const scope = supplied?.kind === "scope" ? supplied.id : task.environment.scope
      if (scope !== undefined && state.finalizers[scope] === undefined) {
        const child = spawnFiber(state, task, [], undefined)
        child.done = true
        child.exit = INTERRUPTED
        child.finishedAt = state.trace.length
        allocate(state, task, { kind: "fiber", task: child.id }, step.target)
        return next()
      }
      if (step.scoped && scope === undefined)
        return task.environment.runtime
          ? problem("scope-ownership", "forkScoped requires an open Scope at the runtime boundary.")
          : unknown("forkScoped requires a caller-supplied Scope")
      const owner = step.daemon ? undefined : step.scoped && scope !== undefined ? { scope } : { task: task.id }
      const child = spawnFiber(state, task, step.inner, owner, step.daemon, step.line)
      allocate(state, task, { kind: "fiber", task: child.id }, step.target)
      return next()
    }
    case "join":
    case "interrupt": {
      const [, fiber] = lookup(state, task, step.target)
      if (fiber?.kind === "deferred" && step.awaitOnly === true) {
        if (fiber.exit === undefined) return []
        task.exit = fiber.exit.kind === "succeeded" ? null : fiber.exit
        return next()
      }
      if (fiber?.kind !== "fiber") return unknown("fiber reference does not resolve to a live lexical allocation")
      const child = state.tasks.find((entry) => entry.id === fiber.task)
      if (child === undefined) return unknown("unknown fiber handle")
      if (step.kind === "interrupt") child.interrupted = true
      push(task, { control: "waiting-fiber", task: child.id, propagate: step.kind === "join" && step.awaitOnly !== true })
      return next()
    }
    case "semaphoreMake":
      allocate(state, task, { kind: "semaphore", capacity: step.permits, used: 0 }, step.name)
      return next()
    case "semaphoreWithPermits": {
      const [id, semaphore] = lookup(state, task, step.name)
      if (semaphore?.kind !== "semaphore" || step.inner === undefined) return unknown("withPermits target or body is unknown")
      if (semaphore.capacity < step.permits) {
        return problem("semaphore-progress", `Requests ${step.permits} permit(s) from a semaphore with capacity ${semaphore.capacity}.`)
      }
      if (semaphore.used + step.permits > semaphore.capacity) return []
      bindEntry(state.handles, id, { ...semaphore, used: semaphore.used + step.permits })
      push(task, ...step.inner, { control: "release-permits", id, amount: step.permits })
      return next()
    }
    case "queueMake":
      if (step.capacity === undefined && step.strategy !== "unbounded") return unknown("queue capacity is unknown")
      allocate(state, task, { kind: "queue", strategy: step.strategy, ...(step.capacity !== undefined ? { capacity: step.capacity } : {}), size: 0, shutdown: false }, step.name)
      return step.strategy === "unbounded" ? problem("queue-bounded", "Queue allocation has no finite capacity.", undefined, true) : next()
    case "queueOp": {
      const [id, queue] = lookup(state, task, step.name)
      if (queue?.kind !== "queue") return unknown("queue operation has no resolved queue")
      if (step.action === "shutdown") bindEntry(state.handles, id, { ...queue, shutdown: true, size: 0 })
      else if (queue.shutdown) task.exit = INTERRUPTED
      else if (step.action === "offer") {
        if (queue.size === queue.capacity && queue.strategy === "bounded") return []
        bindEntry(state.handles, id, { ...queue, size: queue.capacity === undefined ? queue.size + 1 : Math.min(queue.size + 1, queue.capacity) })
      } else {
        if (queue.size === 0) return []
        bindEntry(state.handles, id, { ...queue, size: queue.size - 1 })
      }
      return next()
    }
    case "deferredMake":
      allocate(state, task, { kind: "deferred" }, step.name)
      return next()
    case "deferredOp": {
      const [id, d] = lookup(state, task, step.name)
      if (d?.kind !== "deferred") return unknown("Deferred operation has no resolved Deferred")
      if (step.action === "await") {
        if (d.exit === undefined) return []
        task.exit = d.exit.kind === "succeeded" ? null : d.exit
      } else if (d.exit === undefined) {
        const exit = step.action === "succeed" ? SUCCESS : step.action === "interrupt" ? INTERRUPTED : { kind: "failed" as const, tag: step.errorTag ?? UNTAGGED }
        bindEntry(state.handles, id, { ...d, exit })
      }
      return next()
    }
    case "primitiveSnapshot":
      return step.reads.every((name) => task.environment.reads[name]?.primitive === true)
        ? next()
        : unknown("a Ref snapshot expression can invoke an unresolved object coercion or BigInt operation")
    case "refMake":
      allocate(state, task, { kind: "ref", version: 0, primitive: step.primitive === true }, step.name)
      return next()
    case "refOp": {
      const [id, ref] = lookup(state, task, step.name)
      if (ref?.kind !== "ref") return unknown("Ref operation has no resolved Ref")
      if (step.action === "get") {
        if (step.result !== undefined) bindEntry(task.environment.reads, step.result, { object: id, version: ref.version, primitive: ref.primitive })
      } else {
        const related = step.fromReads ?? (step.fromRead !== undefined ? [step.fromRead] : [])
        const reads = related.map((name) => task.environment.reads[name])
        if (step.readsPrimitive === true && reads.some((read) => read?.primitive !== true)) return unknown("Ref.set could coerce an opaque input")
        if (step.atomic && !ref.primitive) return unknown("Ref callback may coerce an opaque current value")
        const snapshot = reads.find((read) => read !== undefined && read.object === id && read.version !== ref.version)
        bindEntry(state.handles, id, { ...ref, version: ref.version + 1, primitive: step.writesPrimitive === true })
        if (snapshot !== undefined) {
          return problem(
            "ref-atomicity",
            `Ref.set uses a snapshot from version ${snapshot.version} of handle ${id} after another write advanced it to version ${ref.version}.`,
            undefined,
            true
          )
        }
      }
      return next()
    }
    case "recover":
      push(task, ...step.inner, { control: "recover", handlers: step.handlers })
      return next()
    case "catchTag":
    case "catchAll":
      return unknown("handler has no lexical Effect body")
    case "all":
    case "race": {
      const concurrency = step.concurrency ?? (step.kind === "race" ? "unbounded" : "sequential")
      if (step.kind === "all" && (concurrency === "sequential" || concurrency === 1)) {
        push(task, ...step.branches.flat())
        return next()
      }
      const count = limitConcurrency(concurrency, step.branches.length)
      const children = step.branches.slice(0, count).map((body) => spawnFiber(state, task, body, { task: task.id }).id)
      const mode = step.op === "Stream.switchMap dispatch" ? "switch" : step.kind === "all" ? "all" : step.settle === "first" ? "race-first" : "race"
      push(task, { control: "wait-children", children, remaining: step.branches.slice(count), concurrency, mode })
      return next()
    }
    case "streamRun":
      if (step.stream === undefined) return unknown("stream consumer does not have a source")
      push(task, ...materializeStream(step.stream, step.line, step.consumer))
      return next()
    case "streamBuffer":
      return step.strategy === "unbounded" ? problem("stream-buffer", "Stream buffer capacity is unbounded.", undefined, true) : next()
    case "switchMap":
    case "map":
    case "flatMap":
      return step.concurrency === "unbounded" ? problem("stream-concurrency", `${step.op} allows an unbounded number of inner streams in flight.`, undefined, true) : next()
    case "streamSource":
    case "streamTransform":
    case "streamInterruptWhen":
      return unknown("stream instruction outside a materialization scope")
  }
}
