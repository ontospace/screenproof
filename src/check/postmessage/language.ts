// The structural policy is independent of which domains a project trusts.
// A regular language is finite iff its productive states contain no cycle.
import type { Dfa } from "./dfa"

export interface CardinalityResult {
  readonly kind: "empty" | "finite" | "unbounded" | "inconclusive"
  readonly states: number
}
export const originLanguage = (guard: Dfa, domain: Dfa, maxStates = 50_000): CardinalityResult => {
  const nodes: Array<readonly [number, number]> = []
  const ids = new Map<number, number>()
  const predecessors: number[][] = []
  const successors: number[][] = []
  const live: number[] = []
  const add = (g: number, d: number) => {
    const key = g * domain.stateCount + d
    const found = ids.get(key)
    if (found !== undefined) return found
    const id = nodes.length
    nodes.push([g, d])
    ids.set(key, id)
    predecessors.push([])
    successors.push([])
    if (guard.accept[g] && domain.accept[d]) live.push(id)
    return id
  }
  add(guard.start, domain.start)
  for (let i = 0; i < nodes.length; i++) {
    if (nodes.length > maxStates) return { kind: "inconclusive", states: nodes.length }
    const [g, d] = nodes[i]!
    const outgoing = new Set<number>()
    for (let c = 0; c < guard.numClasses; c++) {
      const a = guard.transitions[g * guard.numClasses + c]
      const b = domain.transitions[d * domain.numClasses + c]
      if (a === undefined || b === undefined) continue
      outgoing.add(add(a, b))
    }
    for (const j of outgoing) {
      predecessors[j]!.push(i)
      successors[i]!.push(j)
    }
  }
  const states = nodes.length
  if (!live.length) return { kind: "empty", states }
  const productive = new Set(live)
  for (let i = 0; i < live.length; i++)
    for (const p of predecessors[live[i]!]!) {
      if (!productive.has(p)) {
        productive.add(p)
        live.push(p)
      }
    }
  const indegree = new Uint32Array(states)
  const queue: number[] = []
  for (const v of productive) {
    indegree[v] = predecessors[v]!.filter((p) => productive.has(p)).length
    if (!indegree[v]) queue.push(v)
  }
  for (let i = 0; i < queue.length; i++) {
    for (const n of successors[queue[i]!]!)
      if (productive.has(n)) {
        indegree[n] = indegree[n]! - 1
        if (!indegree[n]) queue.push(n)
      }
  }
  return { kind: queue.length < productive.size ? "unbounded" : "finite", states }
}
