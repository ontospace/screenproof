// Shared graph searches for verification and replay witnesses.
import { guaranteed } from "./guards"
import type { ExpandedConfiguration, ExpandedEdge, ExpandedStatechart } from "./types"

export interface GraphProjection {
  readonly adj: ReadonlyMap<string, readonly string[]>
  readonly parents: ReadonlyMap<string, string | undefined>
  readonly canStop: (key: string) => boolean
}

export interface IndexedStatechart {
  readonly configs: ReadonlyMap<string, ExpandedConfiguration>
  readonly outgoing: ReadonlyMap<string, readonly ExpandedEdge[]>
  readonly possible: GraphProjection
  readonly definite: GraphProjection
}

/** An opaque guard can add a transition, or turn the source into a sink. */
export const indexExpandedStatechart = (expanded: ExpandedStatechart): IndexedStatechart => {
  const configs = new Map(expanded.configurations.map((cfg) => [cfg.key, cfg]))
  const outgoing = new Map<string, ExpandedEdge[]>()
  const possible = new Map<string, string[]>()
  const definite = new Map<string, string[]>()
  const connect = (adj: Map<string, string[]>, edge: ExpandedEdge): void => {
    const dests = adj.get(edge.fromKey) ?? []
    dests.push(edge.toKey)
    adj.set(edge.fromKey, dests)
  }
  for (const edge of expanded.edges) {
    const edges = outgoing.get(edge.fromKey) ?? []
    edges.push(edge)
    outgoing.set(edge.fromKey, edges)
    connect(possible, edge)
  }
  const frontier = new Set(expanded.frontier)
  const enabled = new Set<string>()
  // Alternatives can cover all valuations collectively, even if no single edge is
  // unconditional. Preserve such a transition only when every alternative reaches it.
  for (const [source, edges] of outgoing) {
    const byTarget = new Map<string, ExpandedEdge[]>()
    for (const edge of edges) {
      const group = byTarget.get(edge.toKey) ?? []
      group.push(edge)
      byTarget.set(edge.toKey, group)
    }
    for (const group of byTarget.values()) if (guaranteed(group)) connect(definite, group[0]!)
    if (guaranteed(edges)) enabled.add(source)
  }
  return {
    configs,
    outgoing,
    possible: { adj: possible, parents: buildParentMap(expanded.initialKey, possible), canStop: (key) => !frontier.has(key) && !enabled.has(key) },
    definite: { adj: definite, parents: buildParentMap(expanded.initialKey, definite), canStop: (key) => !frontier.has(key) && !possible.has(key) },
  }
}

export const buildParentMap = (initialKey: string | undefined, adj: ReadonlyMap<string, readonly string[]>): Map<string, string | undefined> => {
  const parents = new Map<string, string | undefined>()
  if (initialKey === undefined) return parents
  parents.set(initialKey, undefined)
  const queue: string[] = [initialKey]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) break
    for (const next of adj.get(cur) ?? []) {
      if (!parents.has(next)) {
        parents.set(next, cur)
        queue.push(next)
      }
    }
  }
  return parents
}

export const reconstructFromParents = (parents: ReadonlyMap<string, string | undefined>, targetKey: string, prefix?: readonly string[]): string[] => {
  const tail: string[] = []
  let cur: string | undefined = targetKey
  while (cur !== undefined) {
    tail.push(cur)
    cur = parents.get(cur)
  }
  tail.reverse()
  if (prefix !== undefined && prefix.length > 0) {
    return [...prefix.slice(0, -1), ...tail]
  }
  return tail
}

/** Iterative-safe Tarjan strongly connected components over an arbitrary directed graph. */
export const computeTarjanSccs = (nodes: readonly string[], adj: ReadonlyMap<string, readonly string[]>): string[][] => {
  let nextIndex = 0
  const index = new Map<string, number>()
  const lowlink = new Map<string, number>()
  const onStack = new Set<string>()
  const stack: string[] = []
  const sccs: string[][] = []

  const visit = (start: string): void => {
    const frames: { node: string; neighborIdx: number }[] = [{ node: start, neighborIdx: 0 }]
    index.set(start, nextIndex)
    lowlink.set(start, nextIndex)
    nextIndex += 1
    stack.push(start)
    onStack.add(start)

    while (frames.length > 0) {
      const frame = frames[frames.length - 1]
      if (frame === undefined) break
      const neighbors = adj.get(frame.node) ?? []
      if (frame.neighborIdx < neighbors.length) {
        const next = neighbors[frame.neighborIdx]
        frame.neighborIdx += 1
        if (next === undefined) continue
        if (!index.has(next)) {
          index.set(next, nextIndex)
          lowlink.set(next, nextIndex)
          nextIndex += 1
          stack.push(next)
          onStack.add(next)
          frames.push({ node: next, neighborIdx: 0 })
        } else if (onStack.has(next)) {
          const curLow = lowlink.get(frame.node) ?? 0
          const nextIdx = index.get(next) ?? 0
          if (nextIdx < curLow) lowlink.set(frame.node, nextIdx)
        }
      } else {
        frames.pop()
        const parent = frames.length > 0 ? frames[frames.length - 1] : undefined
        if (parent !== undefined) {
          const parentLow = lowlink.get(parent.node) ?? 0
          const curLow = lowlink.get(frame.node) ?? 0
          if (curLow < parentLow) lowlink.set(parent.node, curLow)
        }
        if ((lowlink.get(frame.node) ?? -1) === (index.get(frame.node) ?? -2)) {
          const scc: string[] = []
          while (true) {
            const popped = stack.pop()
            if (popped === undefined) break
            onStack.delete(popped)
            scc.push(popped)
            if (popped === frame.node) break
          }
          sccs.push(scc)
        }
      }
    }
  }

  for (const node of nodes) {
    if (!index.has(node)) visit(node)
  }
  return sccs
}
