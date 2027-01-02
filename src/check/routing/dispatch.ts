import { always, both, either, negate, searchCondition, type RouteCondition } from "./condition"
import { branches, priority, requestClasses, type Match } from "./machine"
import type { RouteEntry, RouteFinding } from "./types"

export const active = (route: RouteEntry): RouteCondition => route.activeWhen ?? always

/** The guard alphabet is finite. Completeness is needed to prove inclusion. */
export const possible = (condition: RouteCondition): boolean => {
  if (condition.kind === "constant") return condition.value
  const result = searchCondition(condition, Infinity)
  if (result.status === "budget") throw new Error("Route guard search did not complete.")
  return result.status === "sat"
}

interface Contest {
  readonly first: RouteEntry
  readonly second: RouteEntry
  readonly witness: string
}

interface Dispatch {
  readonly winners: ReadonlyMap<RouteEntry, RouteCondition>
  readonly stateCount: number
  readonly findings: RouteFinding[]
}

const description = (r: RouteEntry): string => `"${r.id}" (${r.pattern})`

/** Check inclusion against the union of winning branches, rather than assuming
 * any one earlier pattern suffices. Guards use the same inputs on both sides. */
export const checkDispatch = (routes: readonly RouteEntry[]): Dispatch => {
  const { classes, stateCount } = requestClasses(branches(routes))
  const languages = new Map<RouteEntry, Set<number>>()
  const selected = new Map<RouteEntry, RouteCondition[]>()
  const blockers = new Map<RouteEntry, Map<RouteEntry, string>>()
  const ties = new Map<string, Contest>()
  for (const [index, { witness, matches }] of classes.entries()) {
    const previous: { match: Match; wins: RouteCondition }[] = []
    let free = always
    for (const match of matches) {
      const route = match.branch.route
      const language = languages.get(route) ?? new Set<number>()
      language.add(index)
      languages.set(route, language)
      const when = active(route)
      const wins = both(when, free)
      for (const prior of previous) {
        if (!possible(both(when, prior.wins))) continue
        const first = prior.match.branch.route
        const competing = blockers.get(route) ?? new Map<RouteEntry, string>()
        if (!competing.has(first)) competing.set(first, witness)
        blockers.set(route, competing)
        if (priority(prior.match, match) !== 0) continue
        const id = `${prior.match.branch.order}:${match.branch.order}`
        if (!ties.has(id)) ties.set(id, { first, second: route, witness })
      }
      if (possible(wins)) {
        const cases = selected.get(route) ?? []
        cases.push(wins)
        selected.set(route, cases)
        previous.push({ match, wins })
      }
      free = both(free, negate(when))
    }
  }

  const findings: RouteFinding[] = []
  const duplicates = new Set<RouteEntry>()
  const winners = new Map([...selected].map(([route, guards]) => [route, either(...guards)]))
  for (const { first, second, witness } of ties.values()) {
    const left = languages.get(first)!
    const right = languages.get(second)!
    const fallback = [...left].every((state) => right.has(state))
    // Angular explicitly tries a more general sibling after a narrower one.
    // This remains a conflict if the sibling has no winning request.
    if (second.owner?.kind === "angular" && fallback && winners.has(second)) continue
    const sameLanguage = left.size === right.size && fallback
    if (!sameLanguage && !winners.has(second)) continue
    if (sameLanguage) duplicates.add(second)
    findings.push({
      severity: sameLanguage || second.owner?.kind === "nextjs" ? "error" : "warning",
      code: sameLanguage ? "duplicate-route" : "route-ambiguous",
      routeId: second.id,
      relatedRouteId: first.id,
      witness,
      message: `Route ${description(second)} ${sameLanguage ? "duplicates" : "overlaps"} earlier route ${description(first)} at "${witness}".`,
    })
  }
  for (const [route, competing] of blockers) {
    if (winners.has(route) || duplicates.has(route)) continue
    const [first, witness] = competing.entries().next().value!
    findings.push({
      severity: "error",
      code: "route-shadowed",
      routeId: route.id,
      relatedRouteId: first.id,
      witness,
      message: `Route ${description(route)} is completely shadowed by ${[...competing.keys()].map(description).join(", ")}. "${witness}" selects "${first.id}".`,
    })
  }
  return { winners, stateCount, findings }
}
