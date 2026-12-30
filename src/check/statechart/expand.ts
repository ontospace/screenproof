// lemmascript-exempt(io-adapter): Hierarchical/parallel statechart product expansion with shallow/deep history and Tarjan SCC utility.
import { isConfigurationCapExceeded } from "./rules"
import type { ExpandedConfiguration, ExpandedEdge, ExpandedStatechart, StateNode, Statechart, StatechartFinding, StatechartOptions, Transition } from "./types"

export const DEFAULT_MAX_CONFIGURATIONS = 2000

const dedupeSort = (values: readonly string[]): string[] => [...new Set(values)].sort()

export const buildNodeMap = (nodes: readonly StateNode[]): Map<string, StateNode> => {
  const map = new Map<string, StateNode>()
  for (const node of nodes) map.set(node.id, node)
  return map
}

export const buildChildrenMap = (nodes: readonly StateNode[]): Map<string, StateNode[]> => {
  const map = new Map<string, StateNode[]>()
  for (const node of nodes) {
    if (node.parent === undefined) continue
    const list = map.get(node.parent)
    if (list !== undefined) list.push(node)
    else map.set(node.parent, [node])
  }
  return map
}

export const ancestorsOf = (nodeMap: ReadonlyMap<string, StateNode>, nodeId: string): string[] => {
  const out: string[] = []
  const seen = new Set<string>([nodeId])
  let cursor = nodeMap.get(nodeId)?.parent
  while (cursor !== undefined && !seen.has(cursor)) {
    seen.add(cursor)
    out.push(cursor)
    cursor = nodeMap.get(cursor)?.parent
  }
  return out
}

const regionIdsFor = (node: StateNode, childrenMap: ReadonlyMap<string, StateNode[]>, nodeMap: ReadonlyMap<string, StateNode>): string[] => {
  if (node.regions !== undefined && node.regions.length > 0) {
    return node.regions.filter((id) => nodeMap.has(id))
  }
  return (childrenMap.get(node.id) ?? []).map((child) => child.id)
}

const expandEntry = (
  nodeId: string,
  nodeMap: ReadonlyMap<string, StateNode>,
  childrenMap: ReadonlyMap<string, StateNode[]>,
  history: Readonly<Record<string, readonly string[]>>,
  findings: StatechartFinding[] | undefined,
  visiting: Set<string>,
  useHistory: boolean
): string[] => {
  if (visiting.has(nodeId)) {
    findings?.push({
      severity: "error",
      code: "initial-cycle",
      nodeId,
      message: `Initial child cycle detected at state "${nodeId}".`,
    })
    return []
  }
  const node = nodeMap.get(nodeId)
  if (node === undefined) return []
  visiting.add(nodeId)

  let leaves: string[] = []
  if (node.kind === "atomic") {
    leaves = [node.id]
  } else if (node.kind === "parallel") {
    const regions = regionIdsFor(node, childrenMap, nodeMap)
    if (regions.length === 0) {
      findings?.push({
        severity: "error",
        code: "empty-parallel-region",
        nodeId: node.id,
        message: `Parallel state "${node.id}" has no valid regions.`,
      })
      leaves = [node.id]
    } else {
      for (const regionId of regions) {
        leaves.push(...expandEntry(regionId, nodeMap, childrenMap, history, findings, visiting, useHistory))
      }
    }
  } else if (useHistory && node.history !== undefined && history[node.id] !== undefined) {
    const remembered = history[node.id] ?? []
    for (const target of remembered) {
      if (node.history === "deep" && nodeMap.get(target)?.kind === "atomic") {
        leaves.push(target)
      } else {
        leaves.push(...expandEntry(target, nodeMap, childrenMap, history, findings, visiting, node.history === "deep"))
      }
    }
  } else if (node.initialChild !== undefined) {
    if (!nodeMap.has(node.initialChild)) {
      findings?.push({
        severity: "error",
        code: "invalid-initial",
        nodeId: node.id,
        message: `State "${node.id}" declares unknown initialChild "${node.initialChild}".`,
      })
      leaves = [node.id]
    } else {
      leaves = expandEntry(node.initialChild, nodeMap, childrenMap, history, findings, visiting, useHistory)
    }
  } else {
    leaves = [node.id]
  }

  visiting.delete(nodeId)
  return dedupeSort(leaves)
}

const activeNodesFromLeaves = (leaves: readonly string[], nodeMap: ReadonlyMap<string, StateNode>): string[] => {
  const all = new Set<string>()
  for (const leaf of leaves) {
    all.add(leaf)
    for (const anc of ancestorsOf(nodeMap, leaf)) all.add(anc)
  }
  return [...all].sort()
}

const tagsFromActiveNodes = (activeNodes: readonly string[], nodeMap: ReadonlyMap<string, StateNode>): string[] => {
  const tags = new Set<string>()
  for (const id of activeNodes) {
    tags.add(id)
    const node = nodeMap.get(id)
    if (node?.tags !== undefined) {
      for (const tag of node.tags) tags.add(tag)
    }
  }
  return [...tags].sort()
}

const buildConfigKey = (activeLeaves: readonly string[], history: Readonly<Record<string, readonly string[]>>): string => {
  const hKeys = Object.keys(history).sort()
  if (hKeys.length === 0) return activeLeaves.join("|")
  const hParts = hKeys.map((k) => `${k}=[${(history[k] ?? []).join(",")}]`)
  return `${activeLeaves.join("|")}::${hParts.join(";")}`
}

const makeConfig = (
  activeLeaves: readonly string[],
  history: Readonly<Record<string, readonly string[]>>,
  nodeMap: ReadonlyMap<string, StateNode>
): ExpandedConfiguration => {
  const sortedLeaves = dedupeSort(activeLeaves)
  const activeNodes = activeNodesFromLeaves(sortedLeaves, nodeMap)
  const tags = tagsFromActiveNodes(activeNodes, nodeMap)
  const isTerminal = sortedLeaves.length > 0 && sortedLeaves.every((id) => nodeMap.get(id)?.isTerminal === true)
  const isRecoveryTarget = activeNodes.some((id) => nodeMap.get(id)?.isRecoveryTarget === true)
  return {
    key: buildConfigKey(sortedLeaves, history),
    activeLeaves: sortedLeaves,
    activeNodes,
    history,
    tags,
    isTerminal,
    isRecoveryTarget,
  }
}

const isDescendantOrSelf = (candidate: string, ancestorId: string, nodeMap: ReadonlyMap<string, StateNode>): boolean =>
  candidate === ancestorId || ancestorsOf(nodeMap, candidate).includes(ancestorId)

const updateHistoryOnExit = (
  prevLeaves: readonly string[],
  prevNodes: readonly string[],
  nextNodes: ReadonlySet<string>,
  prevHistory: Readonly<Record<string, readonly string[]>>,
  nodeMap: ReadonlyMap<string, StateNode>
): Record<string, readonly string[]> => {
  const nextHistory: Record<string, readonly string[]> = { ...prevHistory }
  for (const id of prevNodes) {
    const node = nodeMap.get(id)
    if (node?.history === undefined) continue
    if (nextNodes.has(id)) continue
    if (node.history === "deep") {
      const deepLeaves = prevLeaves.filter((leaf) => isDescendantOrSelf(leaf, id, nodeMap))
      if (deepLeaves.length > 0) nextHistory[id] = dedupeSort(deepLeaves)
    } else {
      const directChildren = prevNodes.filter((n) => nodeMap.get(n)?.parent === id)
      if (directChildren.length > 0) nextHistory[id] = dedupeSort(directChildren)
    }
  }
  return nextHistory
}

const applyTransition = (
  config: ExpandedConfiguration,
  tx: Transition,
  nodeMap: ReadonlyMap<string, StateNode>,
  childrenMap: ReadonlyMap<string, StateNode[]>
): ExpandedConfiguration | undefined => {
  if (!nodeMap.has(tx.to)) return undefined
  const activeSet = new Set(config.activeNodes)
  if (!activeSet.has(tx.from)) return undefined

  const fromAncestors = new Set([tx.from, ...ancestorsOf(nodeMap, tx.from)])
  const toAncestors = new Set([tx.to, ...ancestorsOf(nodeMap, tx.to)])
  // Find lowest common ancestor if both sides are inside a parallel region.
  const parallelAncestor = ancestorsOf(nodeMap, tx.from).find(
    (anc) => nodeMap.get(anc)?.kind === "parallel" && toAncestors.has(anc) && !fromAncestors.has(tx.to)
  )

  let nextLeaves: string[]
  const enteredLeaves = expandEntry(tx.to, nodeMap, childrenMap, config.history, undefined, new Set<string>(), true)
  if (enteredLeaves.length === 0) return undefined

  if (parallelAncestor !== undefined) {
    // Only replace leaves inside the exited region branch; preserve sibling parallel regions.
    const kept = config.activeLeaves.filter((leaf) => !isDescendantOrSelf(leaf, tx.from, nodeMap))
    nextLeaves = dedupeSort([...kept, ...enteredLeaves])
  } else {
    nextLeaves = enteredLeaves
  }

  const nextNodes = new Set(activeNodesFromLeaves(nextLeaves, nodeMap))
  const nextHistory = updateHistoryOnExit(config.activeLeaves, config.activeNodes, nextNodes, config.history, nodeMap)
  return makeConfig(nextLeaves, nextHistory, nodeMap)
}

/** Expand a hierarchical/parallel statechart into reachable configurations with shallow/deep history. */
export const expandStatechart = (
  chart: Statechart,
  options?: StatechartOptions,
  findings?: StatechartFinding[]
): ExpandedStatechart => {
  const maxConfigurations = options?.maxConfigurations ?? DEFAULT_MAX_CONFIGURATIONS
  const nodeMap = buildNodeMap(chart.nodes)
  const childrenMap = buildChildrenMap(chart.nodes)
  const configs: ExpandedConfiguration[] = []
  const configMap = new Map<string, ExpandedConfiguration>()
  const edges: ExpandedEdge[] = []
  const usedActions = new Set<string>()
  let guardAbstracted = false
  let inconclusive = false

  if (!nodeMap.has(chart.initial)) {
    return { configurations: [], edges: [], usedActions: [], guardAbstracted: false, inconclusive: false, maxConfigurations }
  }

  const initLeaves = expandEntry(chart.initial, nodeMap, childrenMap, {}, findings, new Set<string>(), false)
  if (initLeaves.length === 0) {
    return { configurations: [], edges: [], usedActions: [], guardAbstracted: false, inconclusive: false, maxConfigurations }
  }

  const initConfig = makeConfig(initLeaves, {}, nodeMap)
  configs.push(initConfig)
  configMap.set(initConfig.key, initConfig)
  const queue: ExpandedConfiguration[] = [initConfig]
  let head = 0

  while (head < queue.length) {
    const current = queue[head]
    head += 1
    if (current === undefined) break
    const activeSet = new Set(current.activeNodes)

    for (const tx of chart.transitions) {
      if (!activeSet.has(tx.from)) continue
      const isGuarded = tx.guard !== undefined && tx.guard.length > 0
      if (isGuarded) guardAbstracted = true
      if (tx.actionKey !== undefined) usedActions.add(tx.actionKey)

      const next = applyTransition(current, tx, nodeMap, childrenMap)
      if (next === undefined) continue

      edges.push({
        fromKey: current.key,
        toKey: next.key,
        transitionId: tx.id,
        event: tx.event,
        kind: tx.kind,
        ...(tx.actionKey !== undefined ? { actionKey: tx.actionKey } : {}),
        guardAbstracted: isGuarded,
        ...(tx.guard !== undefined ? { guard: tx.guard } : {}),
      })

      if (!configMap.has(next.key)) {
        if (isConfigurationCapExceeded(configs.length, maxConfigurations)) {
          inconclusive = true
          findings?.push({
            severity: "inconclusive",
            code: "configuration-cap-exceeded",
            nodeId: chart.id,
            message: `Product expansion stopped at maxConfigurations=${maxConfigurations}; result is inconclusive.`,
          })
          return {
            initialKey: initConfig.key,
            configurations: configs,
            edges,
            usedActions: [...usedActions].sort(),
            guardAbstracted,
            inconclusive,
            maxConfigurations,
          }
        }
        configMap.set(next.key, next)
        configs.push(next)
        queue.push(next)
      }
    }
  }

  return {
    initialKey: initConfig.key,
    configurations: configs,
    edges,
    usedActions: [...usedActions].sort(),
    guardAbstracted,
    inconclusive,
    maxConfigurations,
  }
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
        const parent = frames[frames.length - 1]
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
