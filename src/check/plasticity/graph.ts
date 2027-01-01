// Saturated transitions for weak bisimulation. Silent closure includes the empty path.
import type { PlasticityLts, PlasticityOptions, PlasticityReport, PlasticityTransition } from "./types"

export const TAU = ""
export type Steps = Map<string, Set<number>>
export type Action = { readonly label: string; readonly isRecovery: boolean }

export interface Graph {
  readonly initial: number
  readonly recovery: ReadonlySet<number>
  readonly steps: (state: number) => Steps
  readonly actions: ReadonlyMap<string, Action>
  readonly count: number
}

export interface Surface {
  readonly id: string
  readonly may: Graph
  readonly must: Graph
}

const silent = (tx: PlasticityTransition): boolean => tx.isRecovery !== true && (tx.label === "tau" || tx.label === TAU)

const add = (out: Steps, key: string, to: number): void => {
  const destinations = out.get(key)
  if (destinations === undefined) out.set(key, new Set([to]))
  else destinations.add(to)
}

const graph = (initial: number, recovery: Set<number>, direct: Steps[], symbols: Map<string, Action>): Graph => {
  const closures = new Map<number, Set<number>>()
  const closure = (start: number): Set<number> => {
    const existing = closures.get(start)
    if (existing !== undefined) return existing
    const reached = new Set([start])
    for (const state of reached) for (const dest of direct[state]?.get(TAU) ?? []) reached.add(dest)
    closures.set(start, reached)
    return reached
  }
  const saturated = new Map<number, Steps>()
  const steps = (start: number): Steps => {
    const existing = saturated.get(start)
    if (existing !== undefined) return existing
    const out: Steps = new Map([[TAU, closure(start)]])
    for (const state of closure(start)) {
      for (const [symbol, destinations] of direct[state] ?? []) {
        if (symbol === TAU) continue
        for (const dest of destinations) for (const end of closure(dest)) add(out, symbol, end)
      }
    }
    saturated.set(start, out)
    return out
  }
  // Reachability differs for the two relations, even when the node ids agree.
  const actions = new Map<string, Action>()
  const reachable = new Set([initial])
  for (const state of reachable) {
    for (const [symbol, destinations] of direct[state] ?? []) {
      const action = symbols.get(symbol)
      if (action) actions.set(symbol, action)
      for (const dest of destinations) reachable.add(dest)
    }
  }
  return { initial, recovery, steps, actions, count: direct.length }
}

export const surface = (lts: PlasticityLts, limit?: number): Surface | string => {
  if (lts.incompleteReason !== undefined) return lts.incompleteReason
  const states = new Set(lts.states)
  if (states.size !== lts.states.length || !states.has(lts.initial)) return "Duplicate states or missing initial state."
  if (lts.recoveryTargets?.some((target) => !states.has(target))) return "Unknown recovery target."
  if (limit !== undefined && (!Number.isSafeInteger(limit) || limit < 1)) return "Invalid or exhausted configuration limit."
  const bySource = new Map<string, PlasticityTransition[]>()
  for (const tx of lts.transitions) {
    if (!states.has(tx.from) || !states.has(tx.to) || typeof tx.label !== "string") return "Invalid transition or undeclared endpoint."
    const adj = bySource.get(tx.from)
    if (adj) adj.push(tx)
    else bySource.set(tx.from, [tx])
  }
  const index = new Map([[lts.initial, 0]])
  const may: Steps[] = []
  const must: Steps[] = []
  const symbols = new Map<string, Action>()
  let uncertain = false
  for (const [name] of index) {
    const possible: Steps = new Map()
    const required: Steps = new Map()
    for (const tx of bySource.get(name) ?? []) {
      const dest = index.get(tx.to) ?? index.size
      if (limit !== undefined && dest >= limit) return "Reachable surface exceeds maxConfigurations=" + limit
      index.set(tx.to, dest)
      const action = { label: tx.label, isRecovery: tx.isRecovery === true }
      const key = silent(tx) ? TAU : JSON.stringify([action.label, action.isRecovery])
      if (key !== TAU) symbols.set(key, action)
      add(possible, key, dest)
      if (tx.optional) uncertain = true
      else add(required, key, dest)
    }
    may.push(possible)
    must.push(required)
  }
  const recovery = new Set<number>()
  for (const name of lts.recoveryTargets ?? []) {
    const i = index.get(name)
    if (i !== undefined) recovery.add(i)
  }
  const full = graph(0, recovery, may, symbols)
  return { id: lts.id, may: full, must: uncertain ? graph(0, recovery, must, symbols) : full }
}

type Witness = NonNullable<PlasticityReport["witness"]>
type Pair = { a: number[]; b: number[]; trace: Action[] }

const moves = (model: Graph, from: number[]): Steps => {
  const out: Steps = new Map()
  for (const state of from) {
    for (const [key, destinations] of model.steps(state)) {
      if (key !== TAU) for (const target of destinations) add(out, key, target)
    }
  }
  return out
}

// A different partition is not itself a trace. Keep every way to match a prefix, including
// nondeterministic alternatives. Accept a trace only when no possible matching run survives.
export const shortestWitness = (a: Surface, b: Surface, options?: PlasticityOptions): Witness | undefined => {
  const maxDepth = options?.maxWitnessDepth ?? 12
  const maxPairs = options?.maxWitnessPairs ?? 10000
  const queue: Pair[] = [{ a: [a.must.initial], b: [b.may.initial], trace: [] }]
  const visited = new Set([JSON.stringify([[a.must.initial], [b.may.initial]])])
  for (const cur of queue) {
    if (cur.trace.length >= maxDepth) continue
    const other = moves(b.may, cur.b)
    for (const [key, left] of moves(a.must, cur.a)) {
      const symbol = a.must.actions.get(key)
      if (!symbol) continue
      const trace = [...cur.trace, symbol]
      const right = other.get(key)
      if (right === undefined) return { surface: a.id, steps: trace }
      if (queue.length >= maxPairs) continue
      const nextA = [...left].sort((x, y) => x - y)
      const nextB = [...right].sort((x, y) => x - y)
      const pair = JSON.stringify([nextA, nextB])
      if (!visited.has(pair)) {
        visited.add(pair)
        queue.push({ a: nextA, b: nextB, trace })
      }
    }
  }
  return undefined
}
