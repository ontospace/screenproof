// lemmascript-exempt(io-adapter): Finite-state LTL/CTL temporal model checker over hierarchical statechart graphs.
import type { StateNode, Statechart, TemporalFinding, TemporalProperty, TemporalReport, Transition } from "./types"

const buildIndex = (chart: Statechart): { nodeMap: Map<string, StateNode>; outgoing: Map<string, Transition[]>; tagMap: Map<string, Set<string>> } => {
  const nodeMap = new Map<string, StateNode>()
  const tagMap = new Map<string, Set<string>>()
  const outgoing = new Map<string, Transition[]>()
  for (const node of chart.nodes) {
    nodeMap.set(node.id, node)
    const tags = new Set<string>(node.tags ?? [])
    tags.add(node.id)
    tagMap.set(node.id, tags)
    outgoing.set(node.id, [])
  }
  const ancestorsOf = (id: string): string[] => {
    const out: string[] = []
    const seen = new Set<string>([id])
    let cur = nodeMap.get(id)?.parent
    while (cur !== undefined && !seen.has(cur)) {
      seen.add(cur)
      out.push(cur)
      cur = nodeMap.get(cur)?.parent
    }
    return out
  }
  for (const node of chart.nodes) {
    const list = outgoing.get(node.id)!
    const ancs = ancestorsOf(node.id)
    for (const tx of chart.transitions) {
      if (tx.from === node.id || ancs.includes(tx.from)) list.push(tx)
    }
  }
  return { nodeMap, outgoing, tagMap }
}

const resolveTarget = (nodeMap: ReadonlyMap<string, StateNode>, id: string): string => {
  let cur = id
  const seen = new Set<string>()
  while (!seen.has(cur)) {
    seen.add(cur)
    const node = nodeMap.get(cur)
    if (!node || node.kind === "atomic" || node.initialChild === undefined || !nodeMap.has(node.initialChild)) return cur
    cur = node.initialChild
  }
  return cur
}

const hasTag = (tagMap: ReadonlyMap<string, Set<string>>, nodeId: string, tag: string): boolean => tagMap.get(nodeId)?.has(tag) === true

const bfsReachable = (chart: Statechart, nodeMap: ReadonlyMap<string, StateNode>, outgoing: ReadonlyMap<string, Transition[]>): Map<string, string[]> => {
  const paths = new Map<string, string[]>()
  const start = resolveTarget(nodeMap, chart.initial)
  if (!nodeMap.has(start)) return paths
  paths.set(start, [start])
  const queue: string[] = [start]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]!
    head += 1
    const base = paths.get(cur)!
    for (const tx of outgoing.get(cur) ?? []) {
      if (!nodeMap.has(tx.to)) continue
      const next = resolveTarget(nodeMap, tx.to)
      if (!paths.has(next)) {
        paths.set(next, [...base, next])
        queue.push(next)
      }
    }
  }
  return paths
}

const canReachTag = (
  startId: string,
  targetTag: string,
  nodeMap: ReadonlyMap<string, StateNode>,
  outgoing: ReadonlyMap<string, Transition[]>,
  tagMap: ReadonlyMap<string, Set<string>>
): boolean => {
  if (hasTag(tagMap, startId, targetTag)) return true
  const seen = new Set<string>([startId])
  const queue: string[] = [startId]
  let head = 0
  while (head < queue.length) {
    const cur = queue[head]!
    head += 1
    for (const tx of outgoing.get(cur) ?? []) {
      if (!nodeMap.has(tx.to)) continue
      const next = resolveTarget(nodeMap, tx.to)
      if (hasTag(tagMap, next, targetTag)) return true
      if (!seen.has(next)) {
        seen.add(next)
        queue.push(next)
      }
    }
  }
  return false
}

const checkAlways = (prop: Extract<TemporalProperty, { kind: "always" }>, paths: ReadonlyMap<string, string[]>, tagMap: ReadonlyMap<string, Set<string>>): TemporalFinding => {
  for (const [nodeId, path] of paths) {
    if (!hasTag(tagMap, nodeId, prop.tag)) {
      return { propertyId: prop.id, kind: prop.kind, ok: false, message: `State "${nodeId}" violates ALWAYS(${prop.tag}).`, counterexample: path }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `ALWAYS(${prop.tag}) holds on all reachable states.` }
}

const checkNeverTogether = (
  prop: Extract<TemporalProperty, { kind: "neverTogether" }>,
  paths: ReadonlyMap<string, string[]>,
  tagMap: ReadonlyMap<string, Set<string>>
): TemporalFinding => {
  for (const [nodeId, path] of paths) {
    if (hasTag(tagMap, nodeId, prop.tagA) && hasTag(tagMap, nodeId, prop.tagB)) {
      return { propertyId: prop.id, kind: prop.kind, ok: false, message: `State "${nodeId}" violates NEVER(${prop.tagA} && ${prop.tagB}).`, counterexample: path }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `NEVER(${prop.tagA} && ${prop.tagB}) holds.` }
}

const checkEventuallyAfter = (
  prop: Extract<TemporalProperty, { kind: "eventuallyAfter" }>,
  paths: ReadonlyMap<string, string[]>,
  nodeMap: ReadonlyMap<string, StateNode>,
  outgoing: ReadonlyMap<string, Transition[]>,
  tagMap: ReadonlyMap<string, Set<string>>
): TemporalFinding => {
  for (const [nodeId, path] of paths) {
    if (hasTag(tagMap, nodeId, prop.triggerTag) && !canReachTag(nodeId, prop.targetTag, nodeMap, outgoing, tagMap)) {
      return {
        propertyId: prop.id,
        kind: prop.kind,
        ok: false,
        message: `State "${nodeId}" satisfies "${prop.triggerTag}" but can never reach "${prop.targetTag}".`,
        counterexample: path,
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `${prop.triggerTag} ==> EVENTUALLY(${prop.targetTag}) holds.` }
}

const checkNextMustBe = (
  prop: Extract<TemporalProperty, { kind: "nextMustBe" }>,
  paths: ReadonlyMap<string, string[]>,
  nodeMap: ReadonlyMap<string, StateNode>,
  outgoing: ReadonlyMap<string, Transition[]>,
  tagMap: ReadonlyMap<string, Set<string>>
): TemporalFinding => {
  for (const [nodeId, path] of paths) {
    if (!hasTag(tagMap, nodeId, prop.fromTag)) continue
    for (const tx of outgoing.get(nodeId) ?? []) {
      if (!nodeMap.has(tx.to)) continue
      const next = resolveTarget(nodeMap, tx.to)
      if (!prop.allowedNextTags.some((t) => hasTag(tagMap, next, t))) {
        return {
          propertyId: prop.id,
          kind: prop.kind,
          ok: false,
          message: `Transition "${tx.id}" moves from "${nodeId}" to "${next}", outside allowed next tags [${prop.allowedNextTags.join(", ")}].`,
          counterexample: [...path, next],
        }
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `NEXT constraint for "${prop.fromTag}" holds.` }
}

const checkForbiddenUntil = (
  prop: Extract<TemporalProperty, { kind: "forbiddenUntil" }>,
  paths: ReadonlyMap<string, string[]>,
  nodeMap: ReadonlyMap<string, StateNode>,
  outgoing: ReadonlyMap<string, Transition[]>,
  tagMap: ReadonlyMap<string, Set<string>>
): TemporalFinding => {
  for (const [nodeId, basePath] of paths) {
    if (!hasTag(tagMap, nodeId, prop.startTag)) continue
    const visited = new Set<string>([nodeId])
    const queue: { id: string; trail: string[] }[] = [{ id: nodeId, trail: [...basePath] }]
    let head = 0
    while (head < queue.length) {
      const cur = queue[head]!
      head += 1
      if (hasTag(tagMap, cur.id, prop.forbiddenTag) && !hasTag(tagMap, cur.id, prop.releaseTag)) {
        return {
          propertyId: prop.id,
          kind: prop.kind,
          ok: false,
          message: `Reached forbidden "${prop.forbiddenTag}" before "${prop.releaseTag}" after "${prop.startTag}".`,
          counterexample: cur.trail,
        }
      }
      if (hasTag(tagMap, cur.id, prop.releaseTag) && cur.id !== nodeId) continue
      for (const tx of outgoing.get(cur.id) ?? []) {
        if (!nodeMap.has(tx.to)) continue
        const next = resolveTarget(nodeMap, tx.to)
        if (!visited.has(next)) {
          visited.add(next)
          queue.push({ id: next, trail: [...cur.trail, next] })
        }
      }
    }
  }
  return { propertyId: prop.id, kind: prop.kind, ok: true, message: `NOT(${prop.forbiddenTag}) UNTIL ${prop.releaseTag} holds.` }
}

/** Verify finite-state LTL/CTL temporal properties over a hierarchical statechart. */
export const verifyTemporalProperties = (chart: Statechart, properties: readonly TemporalProperty[]): TemporalReport => {
  const { nodeMap, outgoing, tagMap } = buildIndex(chart)
  const paths = bfsReachable(chart, nodeMap, outgoing)
  const findings: TemporalFinding[] = []
  for (const prop of properties) {
    if (prop.kind === "always") findings.push(checkAlways(prop, paths, tagMap))
    else if (prop.kind === "neverTogether") findings.push(checkNeverTogether(prop, paths, tagMap))
    else if (prop.kind === "eventuallyAfter") findings.push(checkEventuallyAfter(prop, paths, nodeMap, outgoing, tagMap))
    else if (prop.kind === "nextMustBe") findings.push(checkNextMustBe(prop, paths, nodeMap, outgoing, tagMap))
    else findings.push(checkForbiddenUntil(prop, paths, nodeMap, outgoing, tagMap))
  }
  return {
    ok: findings.every((f) => f.ok),
    checkedCount: properties.length,
    findings,
  }
}
