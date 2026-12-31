// lemmascript-exempt(io-adapter): True CTL/LTL temporal model checker with Tarjan SCC cycles and reachable sink checks for AF/AG(p->AF q)/strong U.
import { computeTarjanSccs, expandStatechart } from "./expand"
import type { ExpandedConfiguration, ExpandedStatechart, Statechart, StatechartOptions, TemporalFinding, TemporalProperty, TemporalReport } from "./types"

interface IndexedGraph {
  readonly cfgMap: Map<string, ExpandedConfiguration>
  readonly adj: Map<string, string[]>
  readonly parents: Map<string, string | undefined>
  readonly reachable: string[]
  readonly tagMap: Map<string, Set<string>>
  readonly guardedEdges: Set<string>
}

const reconstructFromParents = (parents: ReadonlyMap<string, string | undefined>, targetKey: string, prefix?: readonly string[]): string[] => {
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

const buildIndexedGraph = (expanded: ExpandedStatechart): IndexedGraph => {
  const cfgMap = new Map<string, ExpandedConfiguration>()
  const adj = new Map<string, string[]>()
  const tagMap = new Map<string, Set<string>>()
  const guardedEdges = new Set<string>()
  for (const cfg of expanded.configurations) {
    cfgMap.set(cfg.key, cfg)
    adj.set(cfg.key, [])
    tagMap.set(cfg.key, new Set(cfg.tags))
  }
  for (const edge of expanded.edges) {
    adj.get(edge.fromKey)?.push(edge.toKey)
    if (edge.guardAbstracted) guardedEdges.add(`${edge.fromKey}->${edge.toKey}`)
  }
  const parents = new Map<string, string | undefined>()
  const reachable: string[] = []
  if (expanded.initialKey !== undefined) {
    parents.set(expanded.initialKey, undefined)
    reachable.push(expanded.initialKey)
    let head = 0
    while (head < reachable.length) {
      const cur = reachable[head]!
      head += 1
      for (const next of adj.get(cur) ?? []) {
        if (!parents.has(next)) {
          parents.set(next, cur)
          reachable.push(next)
        }
      }
    }
  }
  return { cfgMap, adj, parents, reachable, tagMap, guardedEdges }
}

const hasTag = (g: IndexedGraph, key: string, tag: string): boolean => g.tagMap.get(key)?.has(tag) === true

const pathUsesGuard = (g: IndexedGraph, path: readonly string[]): boolean => {
  for (let i = 0; i + 1 < path.length; i += 1) {
    const a = path[i]
    const b = path[i + 1]
    if (a !== undefined && b !== undefined && g.guardedEdges.has(`${a}->${b}`)) return true
  }
  return false
}

const findAfViolation = (
  startKey: string,
  g: IndexedGraph,
  keepPredicate: (key: string) => boolean,
  targetPredicate: (key: string) => boolean,
  basePath: () => readonly string[]
): { readonly reason: "sink" | "cycle"; readonly counterexample: string[]; readonly cycle?: string[] } | undefined => {
  if (targetPredicate(startKey)) return undefined

  // BFS strictly through ¬target nodes reachable from startKey while staying in keepPredicate (parent pointers).
  const subParents = new Map<string, string | undefined>([[startKey, undefined]])
  const subNodes: string[] = [startKey]
  let head = 0
  while (head < subNodes.length) {
    const cur = subNodes[head]!
    head += 1
    const nexts = g.adj.get(cur) ?? []
    if (nexts.length === 0) {
      return { reason: "sink", counterexample: reconstructFromParents(subParents, cur, basePath()) }
    }
    for (const next of nexts) {
      if (targetPredicate(next)) continue
      if (!keepPredicate(next)) continue
      if (!subParents.has(next)) {
        subParents.set(next, cur)
        subNodes.push(next)
      }
    }
  }

  // Build restricted adjacency over reachable ¬target nodes and run Tarjan SCC.
  const subAdj = new Map<string, string[]>()
  for (const node of subNodes) {
    subAdj.set(
      node,
      (g.adj.get(node) ?? []).filter((n) => subParents.has(n))
    )
  }

  const sccs = computeTarjanSccs(subNodes, subAdj)
  for (const scc of sccs) {
    const only = scc[0]
    const hasCycle = scc.length > 1 || (only !== undefined && (subAdj.get(only) ?? []).includes(only))
    if (hasCycle && only !== undefined) {
      return {
        reason: "cycle",
        counterexample: reconstructFromParents(subParents, only, basePath()),
        cycle: [...scc].sort(),
      }
    }
  }
  return undefined
}

const checkAlways = (prop: Extract<TemporalProperty, { kind: "always" }>, g: IndexedGraph): TemporalFinding => {
  for (const key of g.reachable) {
    if (!hasTag(g, key, prop.tag)) {
      const path = reconstructFromParents(g.parents, key)
      const guarded = pathUsesGuard(g, path)
      return {
        propertyId: prop.id,
        kind: prop.kind,
        ok: false,
        reason: "invariant",
        message: `Configuration "${key}" violates ALWAYS(${prop.tag}).`,
        counterexample: path,
        ...(guarded ? { guardAbstracted: true } : {}),
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `ALWAYS(${prop.tag}) holds on all reachable configurations.` }
}

const checkNeverTogether = (prop: Extract<TemporalProperty, { kind: "neverTogether" }>, g: IndexedGraph): TemporalFinding => {
  for (const key of g.reachable) {
    if (hasTag(g, key, prop.tagA) && hasTag(g, key, prop.tagB)) {
      const path = reconstructFromParents(g.parents, key)
      const guarded = pathUsesGuard(g, path)
      return {
        propertyId: prop.id,
        kind: prop.kind,
        ok: false,
        reason: "invariant",
        message: `Configuration "${key}" violates NEVER(${prop.tagA} && ${prop.tagB}).`,
        counterexample: path,
        ...(guarded ? { guardAbstracted: true } : {}),
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `NEVER(${prop.tagA} && ${prop.tagB}) holds.` }
}

const checkAf = (prop: Extract<TemporalProperty, { kind: "af" }>, initialKey: string | undefined, g: IndexedGraph): TemporalFinding => {
  if (initialKey === undefined) {
    return { propertyId: prop.id, kind: prop.kind, ok: false, reason: "inconclusive", message: "Statechart has no valid initial configuration." }
  }
  const violation = findAfViolation(
    initialKey,
    g,
    () => true,
    (k) => hasTag(g, k, prop.tag),
    () => [initialKey]
  )
  if (violation !== undefined) {
    const guarded = pathUsesGuard(g, violation.counterexample)
    return {
      propertyId: prop.id,
      kind: prop.kind,
      ok: false,
      reason: violation.reason,
      message:
        violation.reason === "sink"
          ? `AF(${prop.tag}) fails: reachable sink state never satisfies "${prop.tag}".`
          : `AF(${prop.tag}) fails: reachable cycle stays forever outside "${prop.tag}".`,
      counterexample: violation.counterexample,
      ...(violation.cycle !== undefined ? { cycle: violation.cycle } : {}),
      ...(guarded ? { guardAbstracted: true } : {}),
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `AF(${prop.tag}) holds on all maximal paths.` }
}

const checkAgImpliesAf = (
  prop: { readonly id: string; readonly kind: "agImpliesAf" | "eventuallyAfter"; readonly triggerTag: string; readonly targetTag: string },
  g: IndexedGraph
): TemporalFinding => {
  for (const key of g.reachable) {
    if (!hasTag(g, key, prop.triggerTag)) continue
    const violation = findAfViolation(
      key,
      g,
      () => true,
      (k) => hasTag(g, k, prop.targetTag),
      () => reconstructFromParents(g.parents, key)
    )
    if (violation !== undefined) {
      const guarded = pathUsesGuard(g, violation.counterexample)
      return {
        propertyId: prop.id,
        kind: prop.kind,
        ok: false,
        reason: violation.reason,
        message:
          violation.reason === "sink"
            ? `AG(${prop.triggerTag} -> AF ${prop.targetTag}) fails: reachable sink state never reaches "${prop.targetTag}".`
            : `AG(${prop.triggerTag} -> AF ${prop.targetTag}) fails: reachable cycle after "${prop.triggerTag}" avoids "${prop.targetTag}" forever.`,
        counterexample: violation.counterexample,
        ...(violation.cycle !== undefined ? { cycle: violation.cycle } : {}),
        ...(guarded ? { guardAbstracted: true } : {}),
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `AG(${prop.triggerTag} -> AF ${prop.targetTag}) holds.` }
}

const checkStrongUntil = (prop: Extract<TemporalProperty, { kind: "strongUntil" }>, initialKey: string | undefined, g: IndexedGraph): TemporalFinding => {
  if (initialKey === undefined) {
    return { propertyId: prop.id, kind: prop.kind, ok: false, reason: "inconclusive", message: "Statechart has no valid initial configuration." }
  }
  // Check no reachable path hits !(hold || target) before target (parent pointers).
  const localParents = new Map<string, string | undefined>([[initialKey, undefined]])
  const queue: string[] = [initialKey]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]!
    head += 1
    if (hasTag(g, cur, prop.targetTag)) continue
    if (!hasTag(g, cur, prop.holdTag)) {
      const trail = reconstructFromParents(localParents, cur)
      const guarded = pathUsesGuard(g, trail)
      return {
        propertyId: prop.id,
        kind: prop.kind,
        ok: false,
        reason: "invariant",
        message: `Strong UNTIL (${prop.holdTag} U ${prop.targetTag}) fails: "${prop.holdTag}" dropped before "${prop.targetTag}".`,
        counterexample: trail,
        ...(guarded ? { guardAbstracted: true } : {}),
      }
    }
    for (const next of g.adj.get(cur) ?? []) {
      if (!localParents.has(next)) {
        localParents.set(next, cur)
        queue.push(next)
      }
    }
  }
  // Check eventuality: no sink or cycle staying in (hold && ¬target).
  const violation = findAfViolation(
    initialKey,
    g,
    (k) => hasTag(g, k, prop.holdTag),
    (k) => hasTag(g, k, prop.targetTag),
    () => [initialKey]
  )
  if (violation !== undefined) {
    const guarded = pathUsesGuard(g, violation.counterexample)
    return {
      propertyId: prop.id,
      kind: prop.kind,
      ok: false,
      reason: violation.reason,
      message:
        violation.reason === "sink"
          ? `Strong UNTIL (${prop.holdTag} U ${prop.targetTag}) fails: reachable sink stays in "${prop.holdTag}" without reaching "${prop.targetTag}".`
          : `Strong UNTIL (${prop.holdTag} U ${prop.targetTag}) fails: reachable cycle stays in "${prop.holdTag}" without reaching "${prop.targetTag}".`,
      counterexample: violation.counterexample,
      ...(violation.cycle !== undefined ? { cycle: violation.cycle } : {}),
      ...(guarded ? { guardAbstracted: true } : {}),
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `Strong UNTIL (${prop.holdTag} U ${prop.targetTag}) holds.` }
}

const checkNextMustBe = (prop: Extract<TemporalProperty, { kind: "nextMustBe" }>, g: IndexedGraph): TemporalFinding => {
  for (const key of g.reachable) {
    if (!hasTag(g, key, prop.fromTag)) continue
    for (const next of g.adj.get(key) ?? []) {
      if (!prop.allowedNextTags.some((t) => hasTag(g, next, t))) {
        const trail = [...reconstructFromParents(g.parents, key), next]
        const guarded = pathUsesGuard(g, trail)
        return {
          propertyId: prop.id,
          kind: prop.kind,
          ok: false,
          reason: "next",
          message: `Transition from "${key}" enters "${next}", outside allowed next tags [${prop.allowedNextTags.join(", ")}].`,
          counterexample: trail,
          ...(guarded ? { guardAbstracted: true } : {}),
        }
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `NEXT constraint for "${prop.fromTag}" holds.` }
}

const checkForbiddenUntil = (prop: Extract<TemporalProperty, { kind: "forbiddenUntil" }>, g: IndexedGraph): TemporalFinding => {
  for (const key of g.reachable) {
    if (!hasTag(g, key, prop.startTag)) continue
    const localParents = new Map<string, string | undefined>([[key, undefined]])
    const queue: string[] = [key]
    let head = 0
    while (head < queue.length) {
      const cur = queue[head]!
      head += 1
      if (hasTag(g, cur, prop.forbiddenTag) && !hasTag(g, cur, prop.releaseTag)) {
        const trail = reconstructFromParents(localParents, cur, reconstructFromParents(g.parents, key))
        const guarded = pathUsesGuard(g, trail)
        return {
          propertyId: prop.id,
          kind: prop.kind,
          ok: false,
          reason: "forbidden",
          message: `Reached forbidden "${prop.forbiddenTag}" before "${prop.releaseTag}" after "${prop.startTag}".`,
          counterexample: trail,
          ...(guarded ? { guardAbstracted: true } : {}),
        }
      }
      if (hasTag(g, cur, prop.releaseTag)) continue
      for (const next of g.adj.get(cur) ?? []) {
        if (!localParents.has(next)) {
          localParents.set(next, cur)
          queue.push(next)
        }
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `NOT(${prop.forbiddenTag}) UNTIL ${prop.releaseTag} holds.` }
}

/** Verify CTL/LTL temporal properties over the expanded statechart Kripke structure. */
export const verifyTemporalProperties = (chart: Statechart, properties: readonly TemporalProperty[], options?: StatechartOptions): TemporalReport => {
  const expanded = expandStatechart(chart, options)
  const g = buildIndexedGraph(expanded)
  const findings: TemporalFinding[] = []
  for (const prop of properties) {
    if (expanded.inconclusive) {
      findings.push({
        propertyId: prop.id,
        kind: prop.kind,
        ok: false,
        reason: "inconclusive",
        message: `Skipped "${prop.id}" because product expansion exceeded maxConfigurations=${expanded.maxConfigurations}.`,
        ...(expanded.guardAbstracted ? { guardAbstracted: true } : {}),
      })
      continue
    }
    if (prop.kind === "always") findings.push(checkAlways(prop, g))
    else if (prop.kind === "neverTogether") findings.push(checkNeverTogether(prop, g))
    else if (prop.kind === "af") findings.push(checkAf(prop, expanded.initialKey, g))
    else if (prop.kind === "agImpliesAf" || prop.kind === "eventuallyAfter") findings.push(checkAgImpliesAf(prop, g))
    else if (prop.kind === "strongUntil") findings.push(checkStrongUntil(prop, expanded.initialKey, g))
    else if (prop.kind === "nextMustBe") findings.push(checkNextMustBe(prop, g))
    else findings.push(checkForbiddenUntil(prop, g))
  }
  return {
    ok: !expanded.inconclusive && findings.every((f) => f.ok),
    inconclusive: expanded.inconclusive,
    guardAbstracted: expanded.guardAbstracted,
    configurationCount: expanded.configurations.length,
    checkedCount: properties.length,
    findings,
  }
}
