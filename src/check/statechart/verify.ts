// lemmascript-exempt(io-adapter): Full hierarchical/parallel statechart verifier with Mermaid and kinetic graph exporters.
import { ancestorsOf, buildNodeMap, expandStatechart } from "./expand"
import { countFindingsBySeverity, isDeadEnd, isStatechartClean, isValidInitialState } from "./rules"
import type { KineticGraph, StateNode, Statechart, StatechartFinding, StatechartOptions, StatechartReport, Transition } from "./types"

const buildTransitionsByFrom = (transitions: readonly Transition[]): Map<string, Transition[]> => {
  const map = new Map<string, Transition[]>()
  for (const tx of transitions) {
    const list = map.get(tx.from)
    if (list !== undefined) list.push(tx)
    else map.set(tx.from, [tx])
  }
  return map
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

const buildAdjacency = (edges: readonly { readonly fromKey: string; readonly toKey: string }[]): Map<string, string[]> => {
  const adj = new Map<string, string[]>()
  for (const edge of edges) {
    const list = adj.get(edge.fromKey)
    if (list !== undefined) list.push(edge.toKey)
    else adj.set(edge.fromKey, [edge.toKey])
  }
  return adj
}

const canReachRecoveryFromNode = (
  nodeId: string,
  nodeMap: ReadonlyMap<string, StateNode>,
  txByFrom: ReadonlyMap<string, readonly Transition[]>,
  recoveryTargets: ReadonlySet<string>,
  ancCache: Map<string, string[]>
): boolean => {
  if (recoveryTargets.has(nodeId)) return true
  const visited = new Set<string>([nodeId])
  const queue: string[] = [nodeId]
  let head = 0
  while (head < queue.length) {
    const current = queue[head]
    head += 1
    if (current === undefined) break
    const sources = [current, ...ancestorsOf(nodeMap, current, ancCache)]
    for (const srcId of sources) {
      const outgoing = txByFrom.get(srcId)
      if (outgoing === undefined) continue
      for (const tx of outgoing) {
        if (!nodeMap.has(tx.to)) continue
        if (tx.kind === "recovery" || recoveryTargets.has(tx.to)) return true
        let target = tx.to
        const seen = new Set<string>()
        while (!seen.has(target)) {
          seen.add(target)
          const n = nodeMap.get(target)
          if (n === undefined || n.kind === "atomic" || n.initialChild === undefined || !nodeMap.has(n.initialChild)) break
          target = n.initialChild
        }
        if (recoveryTargets.has(target)) return true
        if (!visited.has(target)) {
          visited.add(target)
          queue.push(target)
        }
      }
    }
  }
  return false
}

const findDeadEnds = (
  chart: Statechart,
  nodeMap: ReadonlyMap<string, StateNode>,
  txByFrom: ReadonlyMap<string, readonly Transition[]>,
  ancCache: Map<string, string[]>,
  guardAbstracted: boolean,
  findings: StatechartFinding[]
): string[] => {
  const deadEnds: string[] = []
  for (const node of chart.nodes) {
    const ancestors = ancestorsOf(nodeMap, node.id, ancCache)
    const direct = txByFrom.has(node.id)
    const inherited = ancestors.some((anc) => txByFrom.has(anc))
    if (isDeadEnd(node.kind === "atomic", node.isTerminal === true, direct || inherited)) {
      deadEnds.push(node.id)
      findings.push({
        severity: "error",
        code: "dead-end",
        nodeId: node.id,
        message: `Atomic state "${node.id}" has no direct or inherited outgoing transition.`,
        ...(guardAbstracted ? { guardAbstracted: true } : {}),
      })
    }
  }
  return deadEnds
}

const buildParentMap = (initialKey: string | undefined, adj: ReadonlyMap<string, readonly string[]>): Map<string, string | undefined> => {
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

const reconstructPath = (parents: ReadonlyMap<string, string | undefined>, targetKey: string): string[] | undefined => {
  if (!parents.has(targetKey)) return undefined
  const out: string[] = []
  let cur: string | undefined = targetKey
  while (cur !== undefined) {
    out.push(cur)
    cur = parents.get(cur)
  }
  out.reverse()
  return out
}

/** Verify a hierarchical/parallel Harel statechart with shallow/deep history and guard-abstraction disclosure. */
export const verifyStatechart = (chart: Statechart, options?: StatechartOptions): StatechartReport => {
  const nodeMap = buildNodeMap(chart.nodes)
  const txByFrom = buildTransitionsByFrom(chart.transitions)
  const ancCache = new Map<string, string[]>()
  const findings: StatechartFinding[] = []
  validateStructure(chart, nodeMap, findings)

  const expanded = expandStatechart(chart, options, findings)
  const reachableNodes = new Set<string>()
  for (const cfg of expanded.configurations) {
    for (const id of cfg.activeNodes) reachableNodes.add(id)
  }

  if (expanded.guardAbstracted) {
    findings.push({
      severity: "warning",
      code: "guard-abstracted",
      nodeId: chart.id,
      message: "One or more transitions carry guards; reachability and liveness results abstract guards as nondeterministic.",
      guardAbstracted: true,
    })
  }

  const deadEndNodes = findDeadEnds(chart, nodeMap, txByFrom, ancCache, expanded.guardAbstracted, findings)

  const unreachableNodes: string[] = []
  if (!expanded.inconclusive) {
    for (const node of chart.nodes) {
      if (!reachableNodes.has(node.id)) {
        unreachableNodes.push(node.id)
        findings.push({
          severity: "error",
          code: "unreachable-state",
          nodeId: node.id,
          message: `State "${node.id}" is unreachable from initial state "${chart.initial}".`,
          ...(expanded.guardAbstracted ? { guardAbstracted: true } : {}),
        })
      }
    }
  }

  const usedSet = new Set(expanded.usedActions)
  const unreachableActions: string[] = []
  if (!expanded.inconclusive) {
    for (const action of chart.expectedActions ?? []) {
      if (!usedSet.has(action)) {
        unreachableActions.push(action)
        findings.push({
          severity: "error",
          code: "unreachable-action",
          nodeId: chart.initial,
          message: `Expected action "${action}" has no reachable transition.`,
          ...(expanded.guardAbstracted ? { guardAbstracted: true } : {}),
        })
      }
    }
  }

  const recoveryTargets = new Set<string>()
  for (const node of chart.nodes) {
    if (node.isRecoveryTarget === true) recoveryTargets.add(node.id)
  }
  const adj = buildAdjacency(expanded.edges)
  const parents = buildParentMap(expanded.initialKey, adj)
  const unrecoverableErrorStates: string[] = []
  for (const errId of chart.errorStates ?? []) {
    if (!nodeMap.has(errId)) {
      unrecoverableErrorStates.push(errId)
      findings.push({
        severity: "error",
        code: "unrecoverable-error",
        nodeId: errId,
        message: `Declared error state "${errId}" does not exist in statechart.`,
      })
      continue
    }
    if (!canReachRecoveryFromNode(errId, nodeMap, txByFrom, recoveryTargets, ancCache)) {
      unrecoverableErrorStates.push(errId)
      const matchingCfg = expanded.configurations.find((cfg) => cfg.activeNodes.includes(errId))
      const path = matchingCfg !== undefined ? reconstructPath(parents, matchingCfg.key) : undefined
      findings.push({
        severity: "error",
        code: "unrecoverable-error",
        nodeId: errId,
        message: `Error state "${errId}" has no recovery transition back to a valid state.`,
        ...(path !== undefined ? { path } : {}),
      })
    }
  }

  const errorCount = countFindingsBySeverity(
    findings.map((f) => f.severity),
    "error"
  )
  return {
    ok: isStatechartClean(errorCount) && !expanded.inconclusive,
    inconclusive: expanded.inconclusive,
    guardAbstracted: expanded.guardAbstracted,
    configurationCount: expanded.configurations.length,
    reachableNodes: [...reachableNodes].sort(),
    deadEndNodes: deadEndNodes.sort(),
    unreachableNodes: unreachableNodes.sort(),
    unreachableActions: unreachableActions.sort(),
    unrecoverableErrorStates: unrecoverableErrorStates.sort(),
    findings,
  }
}

const safeMermaidId = (raw: string): string => raw.replaceAll(/[^A-Za-z0-9_]/g, "_")

/** Export a statechart as a Mermaid `stateDiagram-v2` string. */
export const exportMermaid = (chart: Statechart): string => {
  const lines: string[] = ["stateDiagram-v2", `  [*] --> ${safeMermaidId(chart.initial)}`]
  for (const node of chart.nodes) {
    const id = safeMermaidId(node.id)
    if (node.kind === "compound" || node.kind === "parallel") {
      lines.push(`  state "${node.id}" as ${id}`)
    }
    if (node.isTerminal === true) lines.push(`  ${id} --> [*]`)
  }
  for (const tx of chart.transitions) {
    const label = tx.guard !== undefined ? `${tx.event} [${tx.guard}]` : tx.event
    lines.push(`  ${safeMermaidId(tx.from)} --> ${safeMermaidId(tx.to)}: ${label}`)
  }
  return `${lines.join("\n")}\n`
}

export const exportStatechartMermaid = exportMermaid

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
      ...(node.history !== undefined ? { history: node.history } : {}),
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
      guardAbstracted: tx.guard !== undefined && tx.guard.length > 0,
      ...(tx.actionKey !== undefined ? { actionKey: tx.actionKey } : {}),
    })),
  }
}
