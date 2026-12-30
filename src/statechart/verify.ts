// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import {
  countFindingsBySeverity,
  hasOutgoingEdge,
  isDeadEnd,
  isInheritedFromAncestor,
  isStatechartClean,
  isValidInitialState,
} from "./rules"
import type { KineticGraph, StateNode, Statechart, StatechartFinding, StatechartReport, Transition } from "./types"

const buildNodeMap = (nodes: readonly StateNode[]): Map<string, StateNode> => {
  const map = new Map<string, StateNode>()
  for (const node of nodes) {
    map.set(node.id, node)
  }
  return map
}

const ancestorsOf = (nodeMap: ReadonlyMap<string, StateNode>, nodeId: string): string[] => {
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

const resolveInitialEntry = (
  nodeMap: ReadonlyMap<string, StateNode>,
  startId: string,
  findings: StatechartFinding[]
): string | undefined => {
  let cursor: string | undefined = startId
  const seen = new Set<string>()
  while (cursor !== undefined) {
    if (seen.has(cursor)) {
      findings.push({
        severity: "error",
        code: "initial-cycle",
        nodeId: cursor,
        message: `Initial child cycle detected at state "${cursor}".`,
      })
      return undefined
    }
    seen.add(cursor)
    const node = nodeMap.get(cursor)
    if (!node) return undefined
    if (node.kind === "atomic" || node.initialChild === undefined) {
      return node.id
    }
    if (!nodeMap.has(node.initialChild)) {
      findings.push({
        severity: "error",
        code: "invalid-initial",
        nodeId: node.id,
        message: `State "${node.id}" declares unknown initialChild "${node.initialChild}".`,
      })
      return node.id
    }
    cursor = node.initialChild
  }
  return undefined
}

const validateStructure = (chart: Statechart, nodeMap: ReadonlyMap<string, StateNode>, findings: StatechartFinding[]): void => {
  const nodeIds = chart.nodes.map((node) => node.id)
  if (!isValidInitialState(nodeIds, chart.initial)) {
    findings.push({
      severity: "error",
      code: "invalid-initial",
      nodeId: chart.initial,
      message: `Statechart initial state "${chart.initial}" does not exist.`,
    })
  }
  for (const node of chart.nodes) {
    if (node.parent !== undefined && !nodeMap.has(node.parent)) {
      findings.push({
        severity: "error",
        code: "orphan-parent",
        nodeId: node.id,
        message: `State "${node.id}" references missing parent "${node.parent}".`,
      })
    }
  }
  for (const tx of chart.transitions) {
    if (!nodeMap.has(tx.from)) {
      findings.push({
        severity: "error",
        code: "invalid-target",
        nodeId: tx.from,
        message: `Transition "${tx.id}" starts from unknown state "${tx.from}".`,
      })
    }
    if (!nodeMap.has(tx.to)) {
      findings.push({
        severity: "error",
        code: "invalid-target",
        nodeId: tx.to,
        message: `Transition "${tx.id}" targets unknown state "${tx.to}".`,
      })
    }
  }
}

const outgoingTransitionsFor = (
  nodeId: string,
  nodeMap: ReadonlyMap<string, StateNode>,
  transitions: readonly Transition[]
): Transition[] => {
  const ancestors = ancestorsOf(nodeMap, nodeId)
  const out: Transition[] = []
  for (const tx of transitions) {
    if (tx.from === nodeId || isInheritedFromAncestor(ancestors, tx.from)) {
      out.push(tx)
    }
  }
  return out
}

const markAncestorsReachable = (nodeId: string, nodeMap: ReadonlyMap<string, StateNode>, reachable: Set<string>): void => {
  reachable.add(nodeId)
  for (const anc of ancestorsOf(nodeMap, nodeId)) {
    reachable.add(anc)
  }
}

const exploreReachability = (
  chart: Statechart,
  nodeMap: ReadonlyMap<string, StateNode>,
  findings: StatechartFinding[]
): { reachable: Set<string>; paths: Map<string, string[]>; usedActions: Set<string> } => {
  const reachable = new Set<string>()
  const paths = new Map<string, string[]>()
  const usedActions = new Set<string>()
  const queue: string[] = []

  const entry = resolveInitialEntry(nodeMap, chart.initial, findings)
  if (entry !== undefined) {
    markAncestorsReachable(entry, nodeMap, reachable)
    paths.set(entry, [entry])
    queue.push(entry)
  }

  let head = 0
  while (head < queue.length) {
    const current = queue[head]!
    head += 1
    const basePath = paths.get(current) ?? [current]
    for (const tx of outgoingTransitionsFor(current, nodeMap, chart.transitions)) {
      if (tx.actionKey !== undefined) usedActions.add(tx.actionKey)
      if (!nodeMap.has(tx.to)) continue
      const target = resolveInitialEntry(nodeMap, tx.to, findings)
      if (target === undefined) continue
      markAncestorsReachable(target, nodeMap, reachable)
      if (!paths.has(target)) {
        paths.set(target, [...basePath, target])
        queue.push(target)
      }
    }
  }

  return { reachable, paths, usedActions }
}

const canReachRecovery = (
  startId: string,
  nodeMap: ReadonlyMap<string, StateNode>,
  transitions: readonly Transition[],
  recoveryTargets: ReadonlySet<string>
): boolean => {
  if (recoveryTargets.has(startId)) return true
  const visited = new Set<string>([startId])
  const queue: string[] = [startId]
  let head = 0
  while (head < queue.length) {
    const current = queue[head]!
    head += 1
    for (const tx of outgoingTransitionsFor(current, nodeMap, transitions)) {
      if (!nodeMap.has(tx.to)) continue
      if (tx.kind === "recovery") return true
      const resolved = resolveInitialEntry(nodeMap, tx.to, [])
      const nextId = resolved ?? tx.to
      if (recoveryTargets.has(nextId) || recoveryTargets.has(tx.to)) return true
      if (!visited.has(nextId)) {
        visited.add(nextId)
        queue.push(nextId)
      }
    }
  }
  return false
}

const findDeadEnds = (chart: Statechart, nodeMap: ReadonlyMap<string, StateNode>, findings: StatechartFinding[]): string[] => {
  const fromIds = chart.transitions.map((tx) => tx.from)
  const deadEnds: string[] = []
  for (const node of chart.nodes) {
    const ancestors = ancestorsOf(nodeMap, node.id)
    const direct = hasOutgoingEdge(fromIds, node.id)
    const inherited = ancestors.some((anc) => hasOutgoingEdge(fromIds, anc))
    if (isDeadEnd(node.kind === "atomic", node.isTerminal === true, direct || inherited)) {
      deadEnds.push(node.id)
      findings.push({
        severity: "error",
        code: "dead-end",
        nodeId: node.id,
        message: `Atomic state "${node.id}" has no direct or inherited outgoing transition.`,
      })
    }
  }
  return deadEnds
}

const findUnreachableStates = (chart: Statechart, reachable: ReadonlySet<string>, findings: StatechartFinding[]): string[] => {
  const out: string[] = []
  for (const node of chart.nodes) {
    if (!reachable.has(node.id)) {
      out.push(node.id)
      findings.push({
        severity: "error",
        code: "unreachable-state",
        nodeId: node.id,
        message: `State "${node.id}" is unreachable from initial state "${chart.initial}".`,
      })
    }
  }
  return out
}

const findUnreachableActions = (chart: Statechart, usedActions: ReadonlySet<string>, findings: StatechartFinding[]): string[] => {
  const out: string[] = []
  for (const action of chart.expectedActions ?? []) {
    if (!usedActions.has(action)) {
      out.push(action)
      findings.push({
        severity: "error",
        code: "unreachable-action",
        nodeId: chart.initial,
        message: `Expected action "${action}" has no reachable transition.`,
      })
    }
  }
  return out
}

const findUnrecoverableErrors = (
  chart: Statechart,
  nodeMap: ReadonlyMap<string, StateNode>,
  paths: ReadonlyMap<string, string[]>,
  findings: StatechartFinding[]
): string[] => {
  const errorIds = chart.errorStates ?? []
  const recoveryTargets = new Set<string>()
  for (const node of chart.nodes) {
    if (node.isRecoveryTarget === true) recoveryTargets.add(node.id)
  }
  const out: string[] = []
  for (const errId of errorIds) {
    if (!nodeMap.has(errId)) {
      out.push(errId)
      findings.push({
        severity: "error",
        code: "unrecoverable-error",
        nodeId: errId,
        message: `Declared error state "${errId}" does not exist in statechart.`,
      })
      continue
    }
    if (!canReachRecovery(errId, nodeMap, chart.transitions, recoveryTargets)) {
      out.push(errId)
      const path = paths.get(errId)
      findings.push({
        severity: "error",
        code: "unrecoverable-error",
        nodeId: errId,
        message: `Error state "${errId}" has no recovery transition back to a valid state.`,
        ...(path !== undefined ? { path } : {}),
      })
    }
  }
  return out
}

/**
 * Verify a hierarchical Harel statechart for dead-ends, unreachable states,
 * unreachable expected actions, and unrecoverable error states.
 */
export const verifyStatechart = (chart: Statechart): StatechartReport => {
  const nodeMap = buildNodeMap(chart.nodes)
  const findings: StatechartFinding[] = []
  validateStructure(chart, nodeMap, findings)
  const { reachable, paths, usedActions } = exploreReachability(chart, nodeMap, findings)
  const deadEndNodes = findDeadEnds(chart, nodeMap, findings)
  const unreachableNodes = findUnreachableStates(chart, reachable, findings)
  const unreachableActions = findUnreachableActions(chart, usedActions, findings)
  const unrecoverableErrorStates = findUnrecoverableErrors(chart, nodeMap, paths, findings)
  const errorCount = countFindingsBySeverity(
    findings.map((f) => f.severity),
    "error"
  )
  return {
    ok: isStatechartClean(errorCount),
    reachableNodes: [...reachable].sort(),
    deadEndNodes: deadEndNodes.sort(),
    unreachableNodes: unreachableNodes.sort(),
    unreachableActions: unreachableActions.sort(),
    unrecoverableErrorStates: unrecoverableErrorStates.sort(),
    findings,
  }
}

const safeMermaidId = (raw: string): string => raw.replaceAll(/[^A-Za-z0-9_]/g, "_")

/** Export a statechart as a Mermaid `stateDiagram-v2` string. */
export const exportStatechartMermaid = (chart: Statechart): string => {
  const lines: string[] = ["stateDiagram-v2", `  [*] --> ${safeMermaidId(chart.initial)}`]
  for (const node of chart.nodes) {
    const id = safeMermaidId(node.id)
    if (node.kind === "compound") {
      lines.push(`  state "${node.id}" as ${id}`)
    }
    if (node.isTerminal === true) {
      lines.push(`  ${id} --> [*]`)
    }
  }
  for (const tx of chart.transitions) {
    const label = tx.guard ? `${tx.event} [${tx.guard}]` : tx.event
    lines.push(`  ${safeMermaidId(tx.from)} --> ${safeMermaidId(tx.to)}: ${label}`)
  }
  return lines.join("\n") + "\n"
}

/** Export a normalized kinetic graph suitable for interactive statechart visualizers. */
export const exportKineticGraph = (chart: Statechart): KineticGraph => {
  const errorSet = new Set(chart.errorStates ?? [])
  return {
    id: chart.id,
    initial: chart.initial,
    nodes: chart.nodes.map((node) => ({
      id: node.id,
      kind: node.kind,
      ...(node.parent !== undefined ? { parent: node.parent } : {}),
      ...(node.initialChild !== undefined ? { initialChild: node.initialChild } : {}),
      regions: [...(node.regions ?? [])],
      tags: [...(node.tags ?? [])],
      isError: errorSet.has(node.id),
      isRecoveryTarget: node.isRecoveryTarget === true,
      isTerminal: node.isTerminal === true,
    })),
    edges: chart.transitions.map((tx) => ({
      id: tx.id,
      from: tx.from,
      to: tx.to,
      event: tx.event,
      kind: tx.kind,
      ...(tx.guard !== undefined ? { guard: tx.guard } : {}),
      ...(tx.actionKey !== undefined ? { actionKey: tx.actionKey } : {}),
    })),
  }
}
