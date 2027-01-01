// Universal temporal properties over reachable configurations, with replayable finite and lasso witnesses.
import { expandStatechart } from "./expand"
import { buildParentMap, computeTarjanSccs, indexExpandedStatechart, reconstructFromParents, type GraphProjection } from "./graph"
import { temporalRequests } from "./property-schema"
import type { Statechart, StatechartFinding, StatechartOptions, TemporalFinding, TemporalProperty, TemporalReport } from "./types"

interface PropertyGraph extends GraphProjection {
  readonly initial: string
  readonly hasTag: (key: string, tag: string) => boolean
}

type Violation = Pick<TemporalFinding, "counterexample" | "cycle" | "message"> & {
  readonly reason: Exclude<NonNullable<TemporalFinding["reason"]>, "inconclusive">
}

const byTag = (g: PropertyGraph, tag: string): string[] => [...g.parents.keys()].filter((key) => g.hasTag(key, tag))

/** Search suffixes beginning at any trigger, up to but excluding release. */
const visitBefore = (
  g: PropertyGraph,
  starts: readonly string[],
  targetTag: string,
  inspect: (key: string, path: () => string[]) => Violation | undefined
): { readonly violation?: Violation; readonly parents: ReadonlyMap<string, string | undefined> } => {
  const queue = starts.filter((key) => !g.hasTag(key, targetTag))
  const parents = new Map<string, string | undefined>(queue.map((key) => [key, undefined]))
  for (let head = 0; head < queue.length; head += 1) {
    const key = queue[head]!
    const violation = inspect(key, () => prefixAndSuffix(g, parents, key))
    if (violation !== undefined) return { violation, parents }
    for (const next of g.adj.get(key) ?? []) {
      if (parents.has(next) || g.hasTag(next, targetTag)) continue
      parents.set(next, key)
      queue.push(next)
    }
  }
  return { parents }
}

const prefixAndSuffix = (g: PropertyGraph, parents: ReadonlyMap<string, string | undefined>, key: string): string[] => {
  const suffix = reconstructFromParents(parents, key)
  const prefix = reconstructFromParents(g.parents, suffix[0]!)
  return [...prefix, ...suffix.slice(1)]
}

/** An SCC is an existence certificate. Extract the actual directed cycle used in the witness. */
const cycleIn = (scc: readonly string[], adj: ReadonlyMap<string, readonly string[]>): string[] | undefined => {
  const start = [...scc].sort()[0]!
  const neighbors = adj.get(start) ?? []
  if (neighbors.includes(start)) return [start]
  if (scc.length <= 1) return undefined

  const members = new Set(scc)
  const within = new Map(scc.map((id) => [id, (adj.get(id) ?? []).filter((next) => members.has(next))]))
  const successor = within.get(start)![0]!
  const backToStart = reconstructFromParents(buildParentMap(successor, within), start)
  return [start, ...backToStart.slice(0, -1)]
}

const findLivenessViolation = (g: PropertyGraph, starts: readonly string[], target: string, property: string): Violation | undefined => {
  const { violation, parents } = visitBefore(g, starts, target, (key, path) =>
    g.canStop(key) ? { reason: "sink", counterexample: path(), message: `${property} fails: a path stops before reaching "${target}".` } : undefined
  )
  if (violation !== undefined) return violation

  const avoidingTarget = new Map([...parents.keys()].map((key) => [key, (g.adj.get(key) ?? []).filter((next) => parents.has(next))]))
  for (const scc of computeTarjanSccs([...parents.keys()], avoidingTarget)) {
    const cycle = cycleIn(scc, avoidingTarget)
    if (cycle === undefined) continue
    return {
      reason: "cycle",
      message: `${property} fails: a reachable cycle avoids "${target}".`,
      counterexample: prefixAndSuffix(g, parents, cycle[0]!),
      cycle,
    }
  }
  return undefined
}

const findViolation = (prop: TemporalProperty, g: PropertyGraph): Violation | undefined => {
  switch (prop.kind) {
    case "always":
    case "neverTogether": {
      const label = prop.kind === "always" ? `ALWAYS(${prop.tag})` : `NEVER(${prop.tagA} && ${prop.tagB})`
      for (const key of g.parents.keys()) {
        const fails = prop.kind === "always" ? !g.hasTag(key, prop.tag) : g.hasTag(key, prop.tagA) && g.hasTag(key, prop.tagB)
        if (fails) return { reason: "invariant", message: `Configuration "${key}" violates ${label}.`, counterexample: reconstructFromParents(g.parents, key) }
      }
      return undefined
    }
    case "af":
      return findLivenessViolation(g, [g.initial], prop.tag, `AF(${prop.tag})`)
    case "agImpliesAf":
    case "eventuallyAfter":
      return findLivenessViolation(g, byTag(g, prop.triggerTag), prop.targetTag, `AG(${prop.triggerTag} -> AF ${prop.targetTag})`)
    case "strongUntil": {
      const label = `Strong UNTIL (${prop.holdTag} U ${prop.targetTag})`
      const { violation } = visitBefore(g, [g.initial], prop.targetTag, (key, path) =>
        !g.hasTag(key, prop.holdTag) ? { reason: "invariant", message: `${label} fails: "${prop.holdTag}" dropped before "${prop.targetTag}".`, counterexample: path() } : undefined
      )
      return violation ?? findLivenessViolation(g, [g.initial], prop.targetTag, label)
    }
    case "nextMustBe":
      for (const key of byTag(g, prop.fromTag)) {
        for (const next of g.adj.get(key) ?? []) {
          if (prop.allowedNextTags.some((tag) => g.hasTag(next, tag))) continue
          return {
            reason: "next",
            message: `Transition from "${key}" enters "${next}", outside allowed next tags [${prop.allowedNextTags.join(", ")}].`,
            counterexample: [...reconstructFromParents(g.parents, key), next],
          }
        }
      }
      return undefined
    case "forbiddenUntil":
      return visitBefore(g, byTag(g, prop.startTag), prop.releaseTag, (key, path) =>
        g.hasTag(key, prop.forbiddenTag)
          ? {
              reason: "forbidden",
              message: `Reached forbidden "${prop.forbiddenTag}" before "${prop.releaseTag}" after "${prop.startTag}".`,
              counterexample: path(),
            }
          : undefined
      ).violation
  }
}

/** Verify the requested properties, separating actual witnesses from guard-dependent alternatives. */
export const verifyTemporalProperties = (chart: Statechart, properties: readonly TemporalProperty[], options?: StatechartOptions): TemporalReport => {
  const expansionFindings: StatechartFinding[] = []
  const expanded = expandStatechart(chart, options, expansionFindings)
  const summary = { configurationCount: expanded.configurations.length, guardAbstracted: expanded.guardAbstracted }
  const requests = temporalRequests(properties)
  if (expanded.initialKey === undefined) {
    const cause = expansionFindings[0]?.message ?? "Statechart has no valid initial configuration."
    return {
      ...summary,
      ok: false,
      inconclusive: true,
      checkedCount: 0,
      findings: requests.map((request) =>
        "failure" in request
          ? request.failure
          : {
              propertyId: request.property.id,
              kind: request.property.kind,
              ok: false,
              reason: "inconclusive",
              message: `Cannot check "${request.property.id}". ${cause}`,
              ...(expanded.guardAbstracted ? { guardAbstracted: true } : {}),
            }
      ),
    }
  }

  const g = indexExpandedStatechart(expanded)
  const tags = new Map(expanded.configurations.map((cfg) => [cfg.key, new Set(cfg.tags)]))
  const common = { initial: expanded.initialKey, hasTag: (key: string, tag: string) => tags.get(key)?.has(tag) === true }
  const definite = { ...common, ...g.definite }
  const possible = { ...common, ...g.possible }
  let checkedCount = 0
  const findings = requests.map((request): TemporalFinding => {
    if ("failure" in request) return request.failure
    const prop = request.property
    const base = { propertyId: prop.id, kind: prop.kind }
    const violation = findViolation(prop, definite)
    if (violation !== undefined) {
      checkedCount += 1
      return { ...base, ...violation, ok: false }
    }
    if (expanded.inconclusive) {
      return { ...base, ok: false, reason: "inconclusive", message: "No counterexample in the explored prefix. " + expansionFindings[0]?.message }
    }
    checkedCount += 1
    const possibleViolation = expanded.guardAbstracted ? findViolation(prop, possible) : undefined
    if (possibleViolation !== undefined) {
      return {
        ...base,
        ...possibleViolation,
        ok: false,
        reason: "inconclusive",
        guardAbstracted: true,
        message: `Opaque guards prevent deciding "${prop.id}". Possible violation: ${possibleViolation.message}`,
      }
    }
    return { ...base, ok: true, message: `Property "${prop.id}" holds on all modeled paths.` }
  })
  return {
    ...summary,
    ok: !expanded.inconclusive && findings.every((f) => f.ok),
    inconclusive: expanded.inconclusive || findings.some((f) => f.reason === "inconclusive"),
    checkedCount,
    findings,
  }
}
