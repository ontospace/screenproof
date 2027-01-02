import type { EffectConcurrency, EffectStep } from "./ir"

export type Exit = { readonly kind: "succeeded" | "interrupted" | "returned" } | { readonly kind: "failed"; readonly tag: string; readonly unresolvedExternalError?: string }
export const SUCCESS: Exit = { kind: "succeeded" }
export const INTERRUPTED: Exit = { kind: "interrupted" }
export const RETURNED: Exit = { kind: "returned" }
export const UNTAGGED = "(untagged failure)"

export type EffectCheck =
  | "scope-ownership"
  | "fiber-cleanup"
  | "resource-release"
  | "semaphore-progress"
  | "queue-bounded"
  | "queue-progress"
  | "deferred-progress"
  | "ref-atomicity"
  | "errors-handled"
  | "services-provided"
  | "stream-concurrency"
  | "stream-guard"
  | "stream-buffer"

export interface Problem {
  readonly check: EffectCheck
  readonly subject?: string
  readonly file?: string
  readonly line: number
  readonly message: string
}

export interface Environment {
  readonly handles: Record<string, number>
  readonly reads: Record<string, { readonly object: number; readonly version: number; readonly primitive: boolean }>
  readonly services: readonly string[]
  readonly scope?: number
  readonly runtime: boolean
}

export type Handle =
  | { readonly kind: "fiber"; readonly task: number }
  | { readonly kind: "scope"; readonly id: number }
  | { readonly kind: "semaphore"; readonly capacity: number; readonly used: number }
  | { readonly kind: "queue"; readonly strategy: "bounded" | "sliding" | "dropping" | "unbounded"; readonly capacity?: number; readonly size: number; readonly shutdown: boolean }
  | { readonly kind: "deferred"; readonly exit?: Exit }
  | { readonly kind: "ref"; readonly version: number; readonly primitive: boolean }

export interface Finalizer {
  readonly steps: readonly EffectStep[]
  readonly environment: Environment
}

export type Frame =
  | { readonly control: "gen" }
  | { readonly control: "resume-environment"; readonly environment: Environment; readonly capturesExit: boolean }
  | { readonly control: "ensure"; readonly finalizer: readonly EffectStep[]; readonly onlyInterrupt: boolean }
  | { readonly control: "resume"; readonly outcome: Exit | null; readonly interruptible: boolean; readonly environment?: Environment }
  | { readonly control: "recover"; readonly handlers: readonly { readonly tag?: string; readonly steps: readonly EffectStep[] }[] }
  | { readonly control: "register"; readonly finalizer: readonly EffectStep[]; readonly scope: number; readonly interruptible: boolean }
  | { readonly control: "scope"; readonly scope: number; readonly environment: Environment }
  | { readonly control: "provided"; readonly services: readonly string[]; readonly inner: readonly EffectStep[]; readonly environment: Environment }
  | { readonly control: "restore"; readonly fields: Pick<Environment, "scope" | "services"> }
  | { readonly control: "release-permits"; readonly id: number; readonly amount: number }
  | {
      readonly control: "wait-children"
      readonly children: readonly number[]
      readonly remaining: readonly (readonly EffectStep[])[]
      readonly concurrency: EffectConcurrency
      readonly mode: "all" | "race" | "race-first" | "switch"
    }
  | { readonly control: "waiting-fiber"; readonly task: number; readonly propagate: boolean }
  | { readonly control: "stream-wait"; readonly repeat?: readonly EffectStep[] }

export type Work = EffectStep | Frame
export type Owner = { readonly scope: number } | { readonly task: number }

export interface Task {
  readonly id: number
  readonly owner?: Owner
  environment: Environment
  work: readonly Work[]
  exit: Exit | null
  done: boolean
  finishedAt?: number
  interrupted: boolean
  interruptible: boolean
  daemon?: boolean
  startLine?: number
}

export interface MachineState {
  tasks: Task[]
  handles: Record<number, Handle>
  finalizers: Record<number, readonly Finalizer[]>
  resources: Record<string, number>
  guards: Readonly<Record<string, boolean>>
  next: number
  trace: readonly string[]
  previous?: number
  yielded: boolean
  hypothetical: boolean
  streamInterruptionObserved: boolean
}

export type Transition = {
  readonly state: MachineState
  readonly yielded?: boolean
  readonly problem?: Problem
  readonly continueAfterProblem?: boolean
  readonly unknown?: string
}

export const cloneTask = (task: Task): Task => ({
  ...task,
  environment: { ...task.environment, handles: table(task.environment.handles), reads: table(task.environment.reads) },
})

export const copyMachine = (state: MachineState): MachineState => ({
  ...state,
  tasks: state.tasks.map(cloneTask),
  handles: table(state.handles),
  finalizers: table(state.finalizers),
  resources: table(state.resources),
})

export const push = (task: Task, ...frames: readonly Work[]): void => {
  task.work = [...frames, ...task.work]
}

export const spawnFiber = (state: MachineState, parent: Task, steps: readonly EffectStep[], owner: Owner | undefined, daemon = false, startLine?: number): Task => {
  const id = state.next++
  const task: Task = {
    ...cloneTask(parent),
    id,
    work: steps,
    exit: null,
    interrupted: false,
    interruptible: true,
    done: false,
    ...(owner !== undefined ? { owner } : {}),
    daemon,
    ...(startLine !== undefined ? { startLine } : {}),
  }
  if (owner === undefined) delete (task as { owner?: Owner }).owner
  state.tasks.push(task)
  return task
}

export const finishScope = (state: MachineState, task: Task, scope: number): readonly Task[] =>
  state.tasks.filter((candidate) => candidate.id !== task.id && !candidate.done && candidate.owner !== undefined && "scope" in candidate.owner && candidate.owner.scope === scope)

export const limitConcurrency = (concurrency: EffectConcurrency, count: number): number => (concurrency === "unbounded" ? count : concurrency === "sequential" ? 1 : concurrency)

export const rootEnvironment = (runtime: boolean): Environment => ({ handles: table(), reads: table(), services: [], runtime })

// User bindings such as "constructor" are names in the modeled environment.
// Neither their first read nor a store may consult Object.prototype.
export const table = <T extends object>(source?: T): T => Object.assign(Object.create(null), source) as T
export const bindEntry = <K extends string | number, V>(entries: Record<K, V>, key: K, item: NoInfer<V>): void => {
  Object.defineProperty(entries, key, { value: item, enumerable: true, writable: true, configurable: true })
}
