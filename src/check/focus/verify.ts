// lemmascript-exempt(io-adapter): P4 static focus-trap escape/return-target proof (Tarjan SCC + BFS) and P16a Focus-Cliff detector.
import { computeTarjanSccs } from "../statechart/expand"
import { isFocusCliffOnUnmount, isFocusReportClean, isFocusTrap, isValidReturnTarget } from "./rules"
import type { FocusEdge, FocusFinding, FocusGraph, FocusNode, FocusReport, UnmountTransition } from "./types"

const isBodyId = (id: string | undefined, nodeMap: ReadonlyMap<string, FocusNode>): boolean => {
  if (id === undefined) return true
  const lower = id.toLowerCase()
  if (lower === "body" || lower === "document.body" || lower === "none") return true
  return nodeMap.get(id)?.kind === "body"
}

const isContainerKind = (kind: FocusNode["kind"]): boolean =>
  kind === "modal" || kind === "dialog" || kind === "drawer" || kind === "roving-group"

const isNodeFocusable = (node: FocusNode | undefined): boolean => {
  if (node === undefined || node.focusable === false || node.inert === true || node.kind === "body") return false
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

const scopeOf = (node: FocusNode | undefined, nodeMap: ReadonlyMap<string, FocusNode>): string | undefined => {
  if (node === undefined) return undefined
  if (node.scope !== undefined) return node.scope
  const seen = new Set<string>()
  let cursor: string | undefined = node.id
  while (cursor !== undefined && !seen.has(cursor)) {
    seen.add(cursor)
    const cur = nodeMap.get(cursor)
    if (cur === undefined) return undefined
    if (isModalLike(cur)) return cur.id
    if (cur.scope !== undefined) return cur.scope
    cursor = cur.parent
  }
  return undefined
}

const buildAdjacency = (nodes: readonly FocusNode[], edges: readonly FocusEdge[]): { adj: Map<string, string[]>; edgeMap: Map<string, FocusEdge[]> } => {
  const adj = new Map<string, string[]>()
  const edgeMap = new Map<string, FocusEdge[]>()
  for (const node of nodes) {
    adj.set(node.id, [])
    edgeMap.set(node.id, [])
  }
  for (const edge of edges) {
    if (adj.has(edge.from) && adj.has(edge.to)) {
      adj.get(edge.from)?.push(edge.to)
      edgeMap.get(edge.from)?.push(edge)
    }
  }
  return { adj, edgeMap }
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

const checkFocusCliffsInternal = (
  unmounts: readonly UnmountTransition[],
  nodeMap: ReadonlyMap<string, FocusNode>,
  findings: FocusFinding[]
): string[] => {
  const cliffs: string[] = []
  for (const event of unmounts) {
    const focusedInSubtree = isInSubtree(event.currentlyFocusedId, event.unmountedNodeId, nodeMap)
    const fallbackNode = event.fallbackFocusId !== undefined ? nodeMap.get(event.fallbackFocusId) : undefined
    const fallbackOutside =
      event.fallbackFocusId !== undefined && !isInSubtree(event.fallbackFocusId, event.unmountedNodeId, nodeMap)
    const hasValidFallback =
      event.fallbackFocusId !== undefined &&
      fallbackOutside &&
      isValidReturnTarget(fallbackNode !== undefined, isNodeFocusable(fallbackNode), isBodyId(event.fallbackFocusId, nodeMap))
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
  const nodeMap = new Map<string, FocusNode>()
  for (const node of graph.nodes) nodeMap.set(node.id, node)
  const findings: FocusFinding[] = []
  const trapSccs: string[][] = []

  if (!nodeMap.has(graph.initialFocusId)) {
    findings.push({
      severity: "error",
      code: "invalid-initial-focus",
      nodeId: graph.initialFocusId,
      message: `Initial focus node "${graph.initialFocusId}" does not exist.`,
    })
  }

  const { adj, edgeMap } = buildAdjacency(graph.nodes, graph.edges)
  const paths = bfsPaths(graph.initialFocusId, adj)

  // Modal/dialog/drawer return-target proof.
  for (const node of graph.nodes) {
    if (!isModalLike(node)) continue
    if (node.returnTarget === undefined) {
      findings.push({
        severity: "error",
        code: "missing-return-target",
        nodeId: node.id,
        message: `Overlay "${node.id}" does not declare a returnTarget to restore focus on close.`,
      })
    } else {
      const target = nodeMap.get(node.returnTarget)
      const ok = isValidReturnTarget(target !== undefined, isNodeFocusable(target), isBodyId(node.returnTarget, nodeMap))
      if (!ok) {
        findings.push({
          severity: "error",
          code: "invalid-return-target",
          nodeId: node.id,
          message: `Overlay "${node.id}" returnTarget "${node.returnTarget}" is missing, inert, unfocusable, or falls back to <body>.`,
        })
      }
    }
  }

  // Tarjan SCC focus-trap proof: any reachable SCC confined to a modal/scoped region
  // with no outgoing escape/close/tab edge leaving that scope is a focus trap.
  const reachableNodes = [...paths.keys()]
  const reachableSet = new Set(reachableNodes)
  const reachableAdj = new Map<string, string[]>()
  for (const id of reachableNodes) {
    reachableAdj.set(
      id,
      (adj.get(id) ?? []).filter((n) => reachableSet.has(n))
    )
  }

  const sccs = computeTarjanSccs(reachableNodes, reachableAdj)
  for (const scc of sccs) {
    if (scc.length === 0) continue
    const sccSet = new Set(scc)
    const first = scc[0]
    if (first === undefined) continue
    const isCyclic = scc.length > 1 || (adj.get(first) ?? []).includes(first)
    const sccScopes = new Set<string>()
    let hasUnscopedNode = false
    for (const id of scc) {
      const sc = scopeOf(nodeMap.get(id), nodeMap)
      if (sc !== undefined) sccScopes.add(sc)
      else hasUnscopedNode = true
    }
    const isScoped = !hasUnscopedNode && sccScopes.size === 1
    let hasOutgoingToOther = false
    let canEscape = false
    for (const id of scc) {
      const myScope = scopeOf(nodeMap.get(id), nodeMap)
      for (const edge of edgeMap.get(id) ?? []) {
        if (!sccSet.has(edge.to)) {
          hasOutgoingToOther = true
          const destScope = scopeOf(nodeMap.get(edge.to), nodeMap)
          if (edge.kind === "escape" || edge.kind === "close" || destScope !== myScope) {
            canEscape = true
          }
        }
      }
    }

    if (isCyclic && isFocusTrap(isScoped, canEscape)) {
      const sortedScc = [...scc].sort()
      trapSccs.push(sortedScc)
      findings.push({
        severity: "error",
        code: "focus-trap",
        nodeId: sortedScc[0] ?? first,
        message: `Scoped focus cycle [${sortedScc.join(", ")}] has no escape/close path outside its scope.`,
        scc: sortedScc,
        path: paths.get(sortedScc[0] ?? first),
      })
    } else if (!isCyclic && !hasOutgoingToOther && isNodeFocusable(nodeMap.get(first))) {
      const firstNode = nodeMap.get(first)
      if (firstNode !== undefined && scopeOf(firstNode, nodeMap) !== undefined) {
        findings.push({
          severity: "error",
          code: "dead-end-focus",
          nodeId: first,
          message: `Focusable node "${first}" inside a modal/scoped region has no outgoing focus or close edge.`,
          path: paths.get(first),
        })
      }
    }
  }

  // Unreachable focusable controls.
  const unreachableNodes: string[] = []
  for (const node of graph.nodes) {
    if (!isNodeFocusable(node)) continue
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
