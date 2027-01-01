// Reachability of hierarchical configurations, including parallel leaves and saved history.
import { classifyGuard } from "./guards"
import { isConfigurationCapExceeded } from "./rules"
import { validateStatechartTopology, type StatechartTopology } from "./structure"
import type { ExpandedConfiguration, ExpandedEdge, ExpandedStatechart, Statechart, StatechartFinding, StatechartOptions, Transition } from "./types"

export { buildParentMap, computeTarjanSccs, reconstructFromParents } from "./graph"

export const DEFAULT_MAX_CONFIGURATIONS = 2000

type History = Readonly<Record<string, readonly string[]>>

const dedupeSort = (values: readonly string[]): string[] => [...new Set(values)].sort()

const lineage = (topology: StatechartTopology, id: string): readonly string[] => [id, ...topology.ancestors(id)]

const isWithin = (topology: StatechartTopology, id: string, ancestor: string): boolean => id === ancestor || topology.ancestors(id).includes(ancestor)

/** Enter from the indicated ancestor to the target, filling all orthogonal regions along the way. */
const enter = (topology: StatechartTopology, ancestor: string, target: string, history: History, useHistory: boolean): string[] => {
  const path = new Map<string, string>()
  let id = target
  while (id !== ancestor) {
    const parent = topology.nodes.get(id)!.parent!
    path.set(parent, id)
    id = parent
  }
  const leaves: string[] = []
  const pending = [{ id: ancestor, restore: useHistory }]
  while (pending.length > 0) {
    const { id: next, restore } = pending.pop()!
    const node = topology.nodes.get(next)!
    const selected = path.get(next)
    const remembered = restore && selected === undefined && Object.hasOwn(history, next) ? history[next] : undefined
    if (node.kind === "atomic") {
      leaves.push(next)
    } else if (remembered !== undefined && node.history === "deep") {
      leaves.push(...remembered)
    } else if (remembered !== undefined && node.history === "shallow") {
      for (const child of remembered) pending.push({ id: child, restore: false })
    } else if (node.kind === "parallel") {
      for (const child of topology.children.get(next) ?? []) pending.push({ id: child, restore })
    } else {
      pending.push({ id: selected ?? node.initialChild!, restore })
    }
  }
  return leaves
}

const makeConfig = (activeLeaves: readonly string[], history: History, topology: StatechartTopology): ExpandedConfiguration => {
  const leaves = dedupeSort(activeLeaves)
  const active = new Set<string>()
  for (const leaf of leaves) {
    for (const id of lineage(topology, leaf)) active.add(id)
  }
  const activeNodes = [...active].sort()
  const tags = new Set<string>(activeNodes)
  for (const id of activeNodes) {
    for (const tag of topology.nodes.get(id)?.tags ?? []) tags.add(tag)
  }
  const historyEntries = Object.keys(history)
    .sort()
    .map((id) => [id, history[id]])
  const first = leaves[0]
  const key = leaves.length === 1 && first !== undefined && !first.startsWith("#") && historyEntries.length === 0 ? first : `#${JSON.stringify([leaves, historyEntries])}`
  return {
    key,
    activeLeaves: leaves,
    activeNodes,
    history,
    tags: [...tags].sort(),
    isTerminal: leaves.every((id) => topology.nodes.get(id)?.isTerminal === true),
    isRecoveryTarget: activeNodes.some((id) => topology.nodes.get(id)?.isRecoveryTarget === true),
  }
}

const rememberHistory = (configuration: ExpandedConfiguration, exited: ReadonlySet<string>, topology: StatechartTopology): History => {
  const next = new Map(Object.entries(configuration.history))
  for (const id of exited) {
    const mode = topology.nodes.get(id)?.history
    if (mode === undefined) continue
    const remembered =
      mode === "deep"
        ? configuration.activeLeaves.filter((leaf) => isWithin(topology, leaf, id))
        : configuration.activeNodes.filter((node) => topology.nodes.get(node)?.parent === id)
    next.set(id, remembered)
  }
  return Object.fromEntries(next)
}

const applyTransition = (config: ExpandedConfiguration, tx: Transition, topology: StatechartTopology): ExpandedConfiguration => {
  const targetLineage = lineage(topology, tx.to)
  const targetAncestors = new Set(targetLineage)
  const scope = lineage(topology, tx.from).find((id) => targetAncestors.has(id))
  const exitScope = tx.to === scope || (tx.from === scope && tx.kind === "external")
  const exited = new Set(config.activeNodes.filter((id) => scope === undefined || (isWithin(topology, id, scope) && (id !== scope || exitScope))))
  const history = rememberHistory(config, exited, topology)
  const kept = config.activeLeaves.filter((leaf) => !exited.has(leaf))
  const entered = enter(topology, scope ?? targetLineage.at(-1)!, tx.to, history, true)
  return makeConfig([...kept, ...entered], history, topology)
}

/**
 * Expand one declared transition at a time. Transitions from active leaves and ancestors
 * are alternatives for the same event. An opaque guard represents a possible transition.
 */
export const expandStatechart = (chart: Statechart, options?: StatechartOptions, findings: StatechartFinding[] = []): ExpandedStatechart => {
  const maxConfigurations = options?.maxConfigurations ?? DEFAULT_MAX_CONFIGURATIONS
  const configurations: ExpandedConfiguration[] = []
  const edges: ExpandedEdge[] = []
  const usedActions = new Set<string>()
  const frontier = new Set<string>()
  let guardAbstracted = false
  const summarize = (inconclusive: boolean, initialKey?: string): ExpandedStatechart => ({
    ...(initialKey !== undefined ? { initialKey } : {}),
    configurations,
    edges,
    ...(frontier.size ? { frontier: [...frontier] } : {}),
    usedActions: [...usedActions].sort(),
    guardAbstracted,
    inconclusive,
    maxConfigurations,
  })
  if (!Number.isSafeInteger(maxConfigurations) || maxConfigurations < 0) {
    findings.push({
      severity: "inconclusive",
      code: "invalid-bound",
      nodeId: chart.id,
      message: "maxConfigurations must be a nonnegative safe integer.",
    })
    return summarize(true)
  }
  const cap = (initialKey?: string): ExpandedStatechart => {
    findings.push({
      severity: "inconclusive",
      code: "configuration-cap-exceeded",
      nodeId: chart.id,
      message: `Product expansion stopped at maxConfigurations=${maxConfigurations}; result is inconclusive.`,
    })
    return summarize(true, initialKey)
  }

  const topology = validateStatechartTopology(chart, findings)
  if (topology === undefined) return summarize(true)
  if (maxConfigurations === 0) return cap()

  const outgoing = new Map<string, { readonly tx: Transition; readonly opaque: boolean }[]>()
  for (const tx of chart.transitions) {
    const guard = classifyGuard(tx.guard)
    if (guard === "never") continue
    const list = outgoing.get(tx.from) ?? []
    list.push({ tx, opaque: guard === "opaque" })
    outgoing.set(tx.from, list)
  }

  const initial = makeConfig(enter(topology, lineage(topology, chart.initial).at(-1)!, chart.initial, {}, false), {}, topology)
  configurations.push(initial)
  const seen = new Set([initial.key])
  for (let head = 0; head < configurations.length; head += 1) {
    const current = configurations[head]!
    for (const id of current.activeNodes) {
      for (const { tx, opaque } of outgoing.get(id) ?? []) {
        guardAbstracted ||= opaque
        const next = applyTransition(current, tx, topology)
        if (!seen.has(next.key)) {
          if (isConfigurationCapExceeded(configurations.length, maxConfigurations)) {
            frontier.add(current.key)
            continue
          }
          seen.add(next.key)
          configurations.push(next)
        }
        if (tx.actionKey !== undefined) usedActions.add(tx.actionKey)
        edges.push({
          fromKey: current.key,
          toKey: next.key,
          transitionId: tx.id,
          event: tx.event,
          kind: tx.kind,
          ...(tx.actionKey !== undefined ? { actionKey: tx.actionKey } : {}),
          guardAbstracted: opaque,
          ...(tx.guard !== undefined ? { guard: tx.guard } : {}),
        })
      }
    }
  }
  return frontier.size > 0 ? cap(initial.key) : summarize(false, initial.key)
}
