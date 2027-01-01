// P4 static focus-trap escape/return-target proof (Tarjan SCC + BFS) and P16a Focus-Cliff detector.
import { checkFocusLifecycle } from "./lifecycle"
import { computeTarjanSccs } from "../statechart/expand"
import { isFocusCliffOnUnmount, isFocusReportClean, isValidReturnTarget } from "./rules"
import type { FocusEdge, FocusFinding, FocusGraph, FocusNode, FocusReport, UnmountTransition } from "./types"

const isBodyId = (id: string | undefined, nodeMap: ReadonlyMap<string, FocusNode>): boolean => {
  if (id === undefined) return true
  const lower = id.toLowerCase()
  if (lower === "body" || lower === "document.body" || lower === "none") return true
  return nodeMap.get(id)?.kind === "body"
}

const isContainerKind = (kind: FocusNode["kind"]): boolean => kind === "modal" || kind === "dialog" || kind === "drawer" || kind === "roving-group"

const isInert = (node: FocusNode, nodeMap: ReadonlyMap<string, FocusNode>): boolean => {
  const seen = new Set<string>()
  let cursor: FocusNode | undefined = node
  while (cursor !== undefined && !seen.has(cursor.id)) {
    if (cursor.inert === true) return true
    seen.add(cursor.id)
    cursor = cursor.parent === undefined ? undefined : nodeMap.get(cursor.parent)
  }
  return false
}

const isNodeFocusable = (node: FocusNode | undefined, nodeMap: ReadonlyMap<string, FocusNode>): boolean => {
  if (node === undefined || node.focusable === false || isBodyId(node.id, nodeMap) || isInert(node, nodeMap)) return false
  if (isContainerKind(node.kind)) return node.focusable === true
  return true
}

const isInSubtree = (nodeId: string, rootId: string, nodeMap: ReadonlyMap<string, FocusNode>): boolean => {
  const seen = new Set<string>()
  let cursor: string | undefined = nodeId
  while (cursor !== undefined && !seen.has(cursor)) {
    if (cursor === rootId) return true
    seen.add(cursor)
    cursor = nodeMap.get(cursor)?.parent
  }
  return false
}

const isModalLike = (node: FocusNode): boolean => node.kind === "modal" || node.kind === "dialog" || node.kind === "drawer"

const scopesOf = (node: FocusNode | undefined, nodeMap: ReadonlyMap<string, FocusNode>): ReadonlySet<string> => {
  const scopes = new Set<string>()
  if (node === undefined) return scopes
  const seen = new Set<string>()
  const queue = [node]
  for (const cur of queue) {
    if (seen.has(cur.id)) continue
    seen.add(cur.id)
    if (isModalLike(cur)) scopes.add(cur.id)
    if (cur.scope !== undefined) scopes.add(cur.scope)
    for (const id of [cur.parent, cur.scope]) {
      if (id === undefined) continue
      const enclosing = nodeMap.get(id)
      if (enclosing !== undefined) queue.push(enclosing)
    }
  }
  return scopes
}

const buildAdjacency = (initialId: string, nodeMap: ReadonlyMap<string, FocusNode>, edges: readonly FocusEdge[]): Map<string, string[]> => {
  const adj = new Map<string, string[]>()
  const focusable = new Set<string>()
  for (const node of nodeMap.values()) {
    if (isNodeFocusable(node, nodeMap)) focusable.add(node.id)
  }
  for (const id of focusable) adj.set(id, [])
  const initial = nodeMap.get(initialId)
  // A page can begin with focus on the body. Dropping focus back to it is not an escape.
  if (initial?.kind === "body" && !isInert(initial, nodeMap)) adj.set(initialId, [])
  for (const edge of edges) {
    if (focusable.has(edge.to)) adj.get(edge.from)?.push(edge.to)
  }
  return adj
}

const bfsPaths = (startId: string, adj: ReadonlyMap<string, readonly string[]>): Map<string, string[]> => {
  const paths = new Map<string, string[]>()
  if (!adj.has(startId)) return paths
  paths.set(startId, [startId])
  const queue: string[] = [startId]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) break
    const base = paths.get(cur) ?? [cur]
    for (const next of adj.get(cur) ?? []) {
      if (!paths.has(next)) {
        paths.set(next, [...base, next])
        queue.push(next)
      }
    }
  }
  return paths
}

/** Work backward from each usable scope exit. Every predecessor in the same scope can use it. */
const findEscapingNodes = (scopes: ReadonlyMap<string, ReadonlySet<string>>, adj: ReadonlyMap<string, readonly string[]>): ReadonlyMap<string, ReadonlySet<string>> => {
  const reverse = new Map<string, string[]>()
  const escaping = new Map<string, Set<string>>()
  for (const [from, next] of adj) {
    for (const to of next) {
      const previous = reverse.get(to)
      if (previous === undefined) reverse.set(to, [from])
      else previous.push(from)
      for (const scope of scopes.get(from) ?? []) {
        if (scopes.get(to)?.has(scope) === true) continue
        const exits = escaping.get(scope)
        if (exits === undefined) escaping.set(scope, new Set([from]))
        else exits.add(from)
      }
    }
  }
  for (const [scope, exits] of escaping) {
    for (const id of exits) {
      for (const previous of reverse.get(id) ?? []) {
        if (scopes.get(previous)?.has(scope) === true) exits.add(previous)
      }
    }
  }
  return escaping
}

const checkFocusCliffsInternal = (unmounts: readonly UnmountTransition[], nodeMap: ReadonlyMap<string, FocusNode>, findings: FocusFinding[]): string[] => {
  const cliffs: string[] = []
  for (const event of unmounts) {
    const focusedInSubtree = isInSubtree(event.currentlyFocusedId, event.unmountedNodeId, nodeMap)
    const fallbackNode = event.fallbackFocusId !== undefined ? nodeMap.get(event.fallbackFocusId) : undefined
    const fallbackOutside = event.fallbackFocusId !== undefined && !isInSubtree(event.fallbackFocusId, event.unmountedNodeId, nodeMap)
    const hasValidFallback =
      event.fallbackFocusId !== undefined &&
      fallbackOutside &&
      isValidReturnTarget(fallbackNode !== undefined, isNodeFocusable(fallbackNode, nodeMap), isBodyId(event.fallbackFocusId, nodeMap))
    if (isFocusCliffOnUnmount(focusedInSubtree, hasValidFallback)) {
      cliffs.push(event.id)
      const detail = event.reason !== undefined ? ` (${event.reason})` : ""
      findings.push({
        severity: "error",
        code: "focus-cliff",
        nodeId: event.currentlyFocusedId,
        message: `Unmounting "${event.unmountedNodeId}" while "${event.currentlyFocusedId}" has focus drops focus to <body>${detail}.`,
      })
    }
  }
  return cliffs
}

/** Standalone P16a Focus-Cliff verifier for unmount/close/delete transitions. */
export const checkFocusCliffs = (
  events: readonly UnmountTransition[],
  nodes: readonly FocusNode[]
): { readonly ok: boolean; readonly focusCliffs: readonly string[]; readonly findings: readonly FocusFinding[] } => {
  const nodeMap = new Map<string, FocusNode>()
  for (const node of nodes) nodeMap.set(node.id, node)
  const findings: FocusFinding[] = []
  const focusCliffs = checkFocusCliffsInternal(events, nodeMap, findings)
  return { ok: isFocusReportClean(findings.length), focusCliffs, findings }
}

/** Verify P4 focus-trap escape, modal return targets, reachability, and P16a Focus-Cliffs. */
export const verifyFocusGraph = (graph: FocusGraph): FocusReport => {
  if (graph.lifecycle !== undefined) return checkFocusLifecycle(graph.lifecycle)
  const nodeMap = new Map<string, FocusNode>()
  for (const node of graph.nodes) nodeMap.set(node.id, node)
  const findings: FocusFinding[] = []
  const trapSccs: string[][] = []

  const adj = buildAdjacency(graph.initialFocusId, nodeMap, graph.edges)
  if (!adj.has(graph.initialFocusId)) {
    findings.push({
      severity: "error",
      code: "invalid-initial-focus",
      nodeId: graph.initialFocusId,
      message: `Initial focus node "${graph.initialFocusId}" is missing, inert, or unfocusable.`,
    })
  }

  const paths = bfsPaths(graph.initialFocusId, adj)

  // Modal/dialog/drawer return-target proof.
  for (const node of graph.nodes) {
    if (!isModalLike(node) || isInert(node, nodeMap) || node.restoresFocusInternally === true) continue
    if (node.returnTarget === undefined) {
      findings.push({
        severity: "error",
        code: "missing-return-target",
        nodeId: node.id,
        message: `Overlay "${node.id}" does not declare a returnTarget to restore focus on close.`,
      })
    } else {
      const target = nodeMap.get(node.returnTarget)
      const ok =
        isValidReturnTarget(target !== undefined, isNodeFocusable(target, nodeMap), isBodyId(node.returnTarget, nodeMap)) &&
        !isInSubtree(node.returnTarget, node.id, nodeMap) &&
        !scopesOf(target, nodeMap).has(node.id)
      if (!ok) {
        findings.push({
          severity: "error",
          code: "invalid-return-target",
          nodeId: node.id,
          message: `Overlay "${node.id}" returnTarget "${node.returnTarget}" must be a focusable node outside the overlay.`,
        })
      }
    }
  }

  // Check reachable SCCs for cycles, and use scope escape reachability across SCCs.
  const reachableNodes = [...paths.keys()]
  const reachableAdj = new Map<string, string[]>()
  const scopes = new Map<string, ReadonlySet<string>>()
  for (const id of reachableNodes) {
    reachableAdj.set(id, adj.get(id) ?? [])
    scopes.set(id, scopesOf(nodeMap.get(id), nodeMap))
  }

  const escaping = findEscapingNodes(scopes, reachableAdj)
  const sccs = computeTarjanSccs(reachableNodes, reachableAdj)
  for (const scc of sccs) {
    const first = scc[0]
    if (first === undefined) continue
    const isCyclic = scc.length > 1 || (adj.get(first) ?? []).includes(first)
    const scope = [...(scopes.get(first) ?? [])].find((id) => escaping.get(id)?.has(first) !== true)
    if (scope === undefined) continue
    if (isCyclic) {
      const sortedScc = [...scc].sort()
      trapSccs.push(sortedScc)
      findings.push({
        severity: "error",
        code: "focus-trap",
        nodeId: sortedScc[0] ?? first,
        message: `Scoped focus cycle [${sortedScc.join(", ")}] has no escape path outside "${scope}".`,
        scc: sortedScc,
        path: paths.get(sortedScc[0] ?? first),
      })
    } else if ((adj.get(first) ?? []).length === 0) {
      findings.push({
        severity: "error",
        code: "dead-end-focus",
        nodeId: first,
        message: `Focusable node "${first}" inside a modal/scoped region has no outgoing focus or close edge.`,
        path: paths.get(first),
      })
    }
  }

  // Unreachable focusable controls.
  const unreachableNodes: string[] = []
  for (const node of graph.nodes) {
    if (!isNodeFocusable(node, nodeMap)) continue
    if (!paths.has(node.id)) {
      unreachableNodes.push(node.id)
      findings.push({
        severity: "error",
        code: "unreachable-control",
        nodeId: node.id,
        message: `Focusable node "${node.id}" is unreachable from initial focus "${graph.initialFocusId}".`,
      })
    }
  }

  const focusCliffs = checkFocusCliffsInternal(graph.unmounts ?? [], nodeMap, findings)
  const errorCount = findings.filter((f) => f.severity === "error").length
  return {
    ok: isFocusReportClean(errorCount),
    trapSccs,
    unreachableNodes: unreachableNodes.sort(),
    focusCliffs: focusCliffs.sort(),
    findings,
  }
}
