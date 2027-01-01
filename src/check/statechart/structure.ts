import type { StateNode, Statechart, StatechartFinding, StatechartFindingCode } from "./types"

export interface StatechartTopology {
  readonly nodes: ReadonlyMap<string, StateNode>
  readonly children: ReadonlyMap<string, readonly string[]>
  readonly ancestors: (id: string) => readonly string[]
}

const validateCycles = (nodes: ReadonlyMap<string, StateNode>, nextId: (node: StateNode) => string | undefined, report: (id: string) => void): void => {
  const done = new Set<string>()
  for (const start of nodes.keys()) {
    const path = new Set<string>()
    let id: string | undefined = start
    while (id !== undefined && !done.has(id)) {
      const node = nodes.get(id)
      if (node === undefined) break
      if (path.has(id)) {
        report(id)
        break
      }
      path.add(id)
      id = nextId(node)
    }
    for (const seen of path) done.add(seen)
  }
}

/** A validated forest with one default child per exclusive container and all parallel regions declared. */
export const validateStatechartTopology = (chart: Statechart, findings: StatechartFinding[]): StatechartTopology | undefined => {
  const issueCount = findings.length
  const error = (code: StatechartFindingCode, nodeId: string, message: string): void => {
    findings.push({ severity: "error", code, nodeId, message })
  }
  const nodes = new Map<string, StateNode>()
  const children = new Map<string, string[]>()
  for (const node of chart.nodes) {
    if (nodes.has(node.id)) error("duplicate-node", node.id, `State "${node.id}" is declared more than once.`)
    nodes.set(node.id, node)
    if (node.parent !== undefined) {
      const siblings = children.get(node.parent) ?? []
      siblings.push(node.id)
      children.set(node.parent, siblings)
    }
  }
  if (!nodes.has(chart.initial)) error("invalid-initial", chart.initial, `Statechart initial state "${chart.initial}" does not exist.`)
  validateCycles(
    nodes,
    (node) => node.parent,
    (id) => error("parent-cycle", id, `Parent hierarchy has a cycle at state "${id}".`)
  )
  validateCycles(
    nodes,
    (node) => node.initialChild,
    (id) => error("initial-cycle", id, `Initial child hierarchy has a cycle at state "${id}".`)
  )
  for (const node of nodes.values()) {
    const direct = children.get(node.id) ?? []
    if (node.parent !== undefined && !nodes.has(node.parent)) {
      error("orphan-parent", node.id, `State "${node.id}" references missing parent "${node.parent}".`)
    }
    if (node.kind === "parallel") {
      const regions = node.regions ?? direct
      if (regions.length === 0) {
        error("empty-parallel-region", node.id, `Parallel state "${node.id}" has no regions.`)
      } else if (new Set(regions).size !== direct.length || regions.length !== direct.length || regions.some((id) => nodes.get(id)?.parent !== node.id)) {
        error("invalid-hierarchy", node.id, `Parallel state "${node.id}" regions must name every direct child exactly once.`)
      }
      if (node.initialChild !== undefined) error("invalid-initial", node.id, `Parallel state "${node.id}" enters all regions and cannot declare an initial child.`)
    } else if (node.kind === "compound" || node.kind === "root") {
      if (node.initialChild === undefined || !direct.includes(node.initialChild)) {
        error("invalid-initial", node.id, `State "${node.id}" must select a direct child as its initial state.`)
      }
    } else if (node.kind === "atomic") {
      if (direct.length !== 0 || node.initialChild !== undefined || node.history !== undefined) {
        error("invalid-hierarchy", node.id, `Atomic state "${node.id}" cannot have children, an initial child, or history.`)
      }
    } else {
      error("invalid-hierarchy", node.id, `State "${node.id}" has an unsupported kind.`)
    }
    if (node.kind !== "parallel" && node.regions !== undefined && node.regions.length > 0) {
      error("invalid-hierarchy", node.id, `Only a parallel state can declare regions.`)
    }
    if (node.history !== undefined && node.history !== "shallow" && node.history !== "deep") {
      error("invalid-hierarchy", node.id, `State "${node.id}" has an unsupported history mode.`)
    }
  }
  const transitionIds = new Set<string>()
  for (const tx of chart.transitions) {
    if (transitionIds.has(tx.id)) error("duplicate-transition", tx.from, `Transition ID "${tx.id}" is declared more than once.`)
    transitionIds.add(tx.id)
    if (!nodes.has(tx.from)) error("invalid-target", tx.from, `Transition "${tx.id}" starts from unknown state "${tx.from}".`)
    if (!nodes.has(tx.to)) error("invalid-target", tx.to, `Transition "${tx.id}" targets unknown state "${tx.to}".`)
    if (tx.kind !== "normal" && tx.kind !== "global" && tx.kind !== "recovery" && tx.kind !== "external") {
      error("invalid-transition", tx.from, `Transition "${tx.id}" has an unsupported kind.`)
    }
  }
  for (const id of chart.errorStates ?? []) {
    if (!nodes.has(id)) error("unrecoverable-error", id, `Declared error state "${id}" does not exist.`)
  }
  if (findings.length !== issueCount) return undefined

  const ancestorCache = new Map<string, readonly string[]>()
  const ancestors = (id: string): readonly string[] => {
    const cached = ancestorCache.get(id)
    if (cached !== undefined) return cached
    const path: string[] = []
    let parent = nodes.get(id)?.parent
    while (parent !== undefined) {
      path.push(parent)
      parent = nodes.get(parent)?.parent
    }
    ancestorCache.set(id, path)
    return path
  }
  return { nodes, children, ancestors }
}
