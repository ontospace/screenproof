import type { Term } from "./auto-proof/float-terms"
import type { PathValue } from "./symbolic-reactive-path-values"
import type { ReactiveProgram } from "./symbolic-reactive-program"
import { scalar, unknown } from "./symbolic-reactive-path-values"

export type PathEvent =
  | { readonly kind: "write"; readonly target: string; readonly value: PathValue; readonly previous: PathValue }
  | { readonly kind: "acquire" | "release" | "abort"; readonly target: string; readonly value: PathValue }
  | { readonly kind: "read"; readonly target: string; readonly deliberatelyUntracked: boolean }
  | { readonly kind: "mutation"; readonly object: number; readonly targetCells: readonly string[]; readonly name: string }
  | { readonly kind: "state-write"; readonly target: string; readonly value: PathValue }
  | { readonly kind: "subscription"; readonly stream: Extract<PathValue, { kind: "observable" }>; readonly handler: PathValue; readonly id: number }
  | { readonly kind: "notify"; readonly target: string; readonly object?: number }
  | { readonly kind: "await" }
  | { readonly kind: "hook" | "register"; readonly name: string }
  | { readonly kind: "stale-write"; readonly target: string }

export interface PathState {
  readonly facts: Term[]
  readonly axiomKeys: Set<string>
  readonly heap: Map<number, ReadonlyMap<string, PathValue>>
  readonly shared: Map<string, PathValue>
  readonly slots: Map<string, PathValue>
  readonly signals: Map<string, PathValue>
  readonly events: PathEvent[]
  readonly cleanups: Extract<PathValue, { kind: "closure" }>[]
  readonly listeners: Map<string, { readonly id: number; readonly controller?: number }>
  readonly managed: Set<number>
  readonly subscriptions: Map<number, Extract<PathValue, { kind: "observable" }>>
  readonly composite: Map<number, ReadonlySet<number>>
  readonly live: Map<number, string>
  readonly consumed: Set<number>
  readonly aborted: Set<number>
  readonly unknown: string[]
  trackingDisabled: boolean
  suspended: boolean
  stale: boolean
  depth: number
}
export type Flow = { readonly state: PathState; readonly value: PathValue; readonly completion?: "return" | "throw" | "stop" | "break" }
export type Operation = Extract<import("./symbolic-reactive-program").Term, { kind: "operation" }>

export interface PathModel {
  readonly program: ReactiveProgram
  readonly symbols: Map<string, Term>
  readonly arbitrarySignals: boolean
  angularOwner?: boolean
  directDeriveReads?: boolean
  allowOpaqueAwait?: boolean
  nextId: number
  operations: number
  onAwait?: (value: PathValue, state: PathState) => readonly Flow[]
}

export const newPath = (): PathState => ({
  facts: [],
  axiomKeys: new Set(),
  heap: new Map(),
  shared: new Map(),
  slots: new Map(),
  signals: new Map(),
  events: [],
  cleanups: [],
  live: new Map(),
  listeners: new Map(),
  managed: new Set(),
  subscriptions: new Map(),
  composite: new Map(),
  consumed: new Set(),
  aborted: new Set(),
  unknown: [],
  trackingDisabled: false,
  suspended: false,
  stale: false,
  depth: 0,
})
export const copyPath = (s: PathState, facts: readonly Term[] = s.facts): PathState => ({
  ...s,
  facts: [...facts],
  axiomKeys: new Set(s.axiomKeys),
  heap: new Map(s.heap),
  shared: new Map(s.shared),
  slots: new Map(s.slots),
  signals: new Map(s.signals),
  events: [...s.events],
  cleanups: [...s.cleanups],
  live: new Map(s.live),
  listeners: new Map(s.listeners),
  managed: new Set(s.managed),
  subscriptions: new Map(s.subscriptions),
  composite: new Map(s.composite),
  consumed: new Set(s.consumed),
  aborted: new Set(s.aborted),
  unknown: [...s.unknown],
})
export const symbol = (m: PathModel, id: string, sort: "Bool" | "Float64", label = id): PathValue => {
  const existing = m.symbols.get(id)
  if (existing !== undefined) return scalar(existing)
  const t: Term = { kind: "symbol", id: `p${m.symbols.size}`, sort, label, input: true }
  m.symbols.set(id, t)
  return scalar(t)
}
export const externalValue = (m: PathModel, id: string): PathValue => {
  const type = m.program.external.get(id)
  const label = id.split(":").at(-1) ?? id
  if (type === "number" || type === "boolean") return symbol(m, id, type === "number" ? "Float64" : "Bool", label)
  if (type === "string") return { kind: "unknown", stringId: id, valueId: id, reason: `Symbolic string input ${label}` }
  return { kind: "unknown", valueId: id, reason: "Read of an unmodeled external input" }
}
export const unresolved = (state: PathState, reason: string): Flow => {
  state.unknown.push(reason)
  return { state, value: unknown(reason), completion: "stop" }
}
