import { expandStatechart } from "./expand"
import { indexExpandedStatechart, reconstructFromParents, type IndexedStatechart } from "./graph"
import { choices, classifyGuard, guaranteed } from "./guards"
import { isDeadEnd } from "./rules"
import type { ExpandedEdge, KineticGraph, Statechart, StatechartFinding, StatechartOptions, StatechartReport } from "./types"

const reportGuarded = (finding: Omit<StatechartFinding, "severity" | "guardAbstracted">, definite: boolean): StatechartFinding => ({
  ...finding,
  severity: definite ? "error" : "inconclusive",
  ...(definite ? {} : { guardAbstracted: true }),
})

const checkEventChoices = (g: IndexedStatechart, findings: StatechartFinding[]): void => {
  for (const [key, edges] of g.outgoing) {
    const events = new Map<string, ExpandedEdge[]>()
    for (const edge of edges) {
      const variants = events.get(edge.event) ?? []
      variants.push(edge)
      events.set(edge.event, variants)
    }
    for (const [event, variants] of events) {
      if (variants.length < 2) continue
      const unguarded = variants.filter((edge) => !edge.guardAbstracted)
      const { overlap } = choices(variants)
      if (overlap === "never") continue
      const definite = g.definite.parents.has(key) && (unguarded.length >= 2 || overlap === "always")
      const transitionIds = (definite && unguarded.length >= 2 ? unguarded : variants).map((edge) => edge.transitionId).sort()
      findings.push(
        reportGuarded(
          {
            code: "nondeterministic-transition",
            nodeId: key,
            transitionIds,
            path: reconstructFromParents(definite ? g.definite.parents : g.possible.parents, key),
            message: `Event "${event}" ${definite ? "enables" : "may enable"} at least two of the transitions in configuration "${key}": ${transitionIds.join(", ")}.`,
          },
          definite
        )
      )
    }
  }
}

const checkDeadEnds = (chart: Statechart, g: IndexedStatechart, possibleNodes: ReadonlySet<string>, findings: StatechartFinding[], partial: boolean): void => {
  const isTerminal = new Set(chart.nodes.filter((node) => node.isTerminal === true).map((node) => node.id))
  for (const [key, cfg] of g.configs) {
    if (cfg.isTerminal || !g.possible.canStop(key)) continue
    const definite = g.definite.parents.has(key) && g.definite.canStop(key)
    const path = reconstructFromParents(definite ? g.definite.parents : g.possible.parents, key)
    for (const leaf of cfg.activeLeaves) {
      if (isTerminal.has(leaf)) continue
      findings.push(
        reportGuarded(
          {
            code: "dead-end",
            nodeId: leaf,
            path,
            message: `Nonterminal configuration "${key}" ${definite ? "has" : "may have"} no enabled transition.`,
          },
          definite
        )
      )
    }
  }

  if (partial) return
  // Preserve the declaration check for absent nonterminal leaves, alongside reachable deadlocks above.
  const nodes = new Map(chart.nodes.map((node) => [node.id, node]))
  const possibleSources = new Set(chart.transitions.filter((tx) => classifyGuard(tx.guard) !== "never").map((tx) => tx.from))
  for (const node of chart.nodes) {
    if (possibleNodes.has(node.id)) continue
    let source: string | undefined = node.id
    while (source !== undefined && !possibleSources.has(source)) source = nodes.get(source)?.parent
    if (!isDeadEnd(node.kind === "atomic", node.isTerminal === true, source !== undefined)) continue
    findings.push({
      severity: "error",
      code: "dead-end",
      nodeId: node.id,
      message: `Atomic state "${node.id}" has no declared direct or inherited outgoing transition that can be enabled.`,
    })
  }
}

/** Backward reachability from healthy recovery targets and edges entering a healthy configuration. */
const recoverableConfigurations = (g: IndexedStatechart, errorStates: ReadonlySet<string>, definite: boolean): ReadonlySet<string> => {
  const healthy = new Set([...g.configs.values()].filter((cfg) => !cfg.activeNodes.some((id) => errorStates.has(id))).map((cfg) => cfg.key))
  const canRecover = new Set([...g.configs.values()].filter((cfg) => healthy.has(cfg.key) && cfg.isRecoveryTarget).map((cfg) => cfg.key))
  const predecessors = new Map<string, Set<string>>()
  const hasPath = (edges: readonly ExpandedEdge[]): boolean => {
    const valid = edges.filter((edge) => canRecover.has(edge.toKey) || (edge.kind === "recovery" && healthy.has(edge.toKey)))
    return definite ? guaranteed(valid) : valid.length > 0
  }
  for (const [source, edges] of g.outgoing) {
    if (hasPath(edges)) canRecover.add(source)
    for (const edge of edges) {
      const earlier = predecessors.get(edge.toKey) ?? new Set<string>()
      earlier.add(edge.fromKey)
      predecessors.set(edge.toKey, earlier)
    }
  }
  for (const key of canRecover) {
    for (const source of predecessors.get(key) ?? []) {
      if (!canRecover.has(source) && hasPath(g.outgoing.get(source) ?? [])) canRecover.add(source)
    }
  }
  return canRecover
}

const checkRecovery = (chart: Statechart, g: IndexedStatechart, findings: StatechartFinding[]): void => {
  const errors = new Set(chart.errorStates ?? [])
  if (errors.size === 0) return
  const possibleRecovery = recoverableConfigurations(g, errors, false)
  const definiteRecovery = recoverableConfigurations(g, errors, true)
  for (const [key, cfg] of g.configs) {
    if (definiteRecovery.has(key)) continue
    const definite = g.definite.parents.has(key) && !possibleRecovery.has(key)
    for (const nodeId of cfg.activeNodes) {
      if (!errors.has(nodeId)) continue
      findings.push(
        reportGuarded(
          {
            code: "unrecoverable-error",
            nodeId,
            path: reconstructFromParents(definite ? g.definite.parents : g.possible.parents, key),
            message: definite
              ? `Error state "${nodeId}" has no recovery path from configuration "${key}".`
              : `Recovery from error state "${nodeId}" in configuration "${key}" depends on opaque guards.`,
          },
          definite
        )
      )
    }
  }
}

const checkCoverage = (
  chart: Statechart,
  g: IndexedStatechart,
  possibleNodes: ReadonlySet<string>,
  definiteNodes: ReadonlySet<string>,
  usedActions: readonly string[],
  findings: StatechartFinding[]
): void => {
  for (const node of chart.nodes) {
    if (definiteNodes.has(node.id)) continue
    const possible = possibleNodes.has(node.id)
    findings.push(
      reportGuarded(
        {
          code: "unreachable-state",
          nodeId: node.id,
          message: possible ? `Reachability of state "${node.id}" depends on opaque guards.` : `State "${node.id}" is unreachable from initial state "${chart.initial}".`,
        },
        !possible
      )
    )
  }
  const possibleActions = new Set(usedActions)
  const definiteActions = new Set<string>()
  for (const key of g.definite.parents.keys()) {
    const byAction = new Map<string, ExpandedEdge[]>()
    for (const edge of g.outgoing.get(key) ?? []) {
      if (edge.actionKey === undefined) continue
      const group = byAction.get(edge.actionKey) ?? []
      group.push(edge)
      byAction.set(edge.actionKey, group)
    }
    for (const [action, edges] of byAction) if (guaranteed(edges)) definiteActions.add(action)
  }
  for (const action of new Set(chart.expectedActions ?? [])) {
    if (definiteActions.has(action)) continue
    const possible = possibleActions.has(action)
    findings.push(
      reportGuarded(
        {
          code: "unreachable-action",
          nodeId: chart.initial,
          message: possible ? `Reachability of expected action "${action}" depends on opaque guards.` : `Expected action "${action}" has no reachable transition.`,
        },
        !possible
      )
    )
  }
}

/** Verify reachable configurations, enabled event choices, coverage, dead ends, and recovery. */
export const verifyStatechart = (chart: Statechart, options?: StatechartOptions): StatechartReport => {
  const findings: StatechartFinding[] = []
  const expanded = expandStatechart(chart, options, findings)
  const g = indexExpandedStatechart(expanded)
  const possibleNodes = new Set<string>()
  const definiteNodes = new Set<string>()
  for (const cfg of expanded.configurations) {
    for (const id of cfg.activeNodes) {
      possibleNodes.add(id)
      if (g.definite.parents.has(cfg.key)) definiteNodes.add(id)
    }
  }
  if (expanded.guardAbstracted) {
    findings.push({
      severity: "warning",
      code: "guard-abstracted",
      nodeId: chart.id,
      message: "Reachable opaque guards may enable or disable transitions.",
      guardAbstracted: true,
    })
  }
  if (expanded.initialKey !== undefined) {
    checkEventChoices(g, findings)
    checkDeadEnds(chart, g, possibleNodes, findings, expanded.inconclusive)
  }
  if (!expanded.inconclusive) {
    checkCoverage(chart, g, possibleNodes, definiteNodes, expanded.usedActions, findings)
    checkRecovery(chart, g, findings)
  }

  const errorIds = (code: StatechartFinding["code"]): string[] => [...new Set(findings.filter((f) => f.severity === "error" && f.code === code).map((f) => f.nodeId))].sort()
  const unreachableActions = expanded.inconclusive ? [] : [...new Set(chart.expectedActions ?? [])].filter((action) => !expanded.usedActions.includes(action)).sort()
  const inconclusive = expanded.inconclusive || findings.some((f) => f.severity === "inconclusive")
  return {
    ok: !inconclusive && findings.every((f) => f.severity !== "error"),
    inconclusive,
    guardAbstracted: expanded.guardAbstracted,
    configurationCount: expanded.configurations.length,
    reachableNodes: [...definiteNodes].sort(),
    deadEndNodes: errorIds("dead-end"),
    unreachableNodes: errorIds("unreachable-state"),
    unreachableActions,
    unrecoverableErrorStates: errorIds("unrecoverable-error"),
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
      guardAbstracted: classifyGuard(tx.guard) === "opaque",
      ...(tx.actionKey !== undefined ? { actionKey: tx.actionKey } : {}),
    })),
  }
}
