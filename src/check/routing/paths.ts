import { accepts, branches, byOwner, concreteMatches, ownerKey, parsePattern } from "./machine"
import { always, both, negate, type RouteCondition } from "./condition"
import { active, possible } from "./dispatch"
import type { ParsedRoute, RouteEntry, RouteOwner, RouteSegment, RouteTable } from "./types"

const isGroup = (part: string): boolean => part.startsWith("(") && part.endsWith(")")

const pathParts = (path: string): string[] | undefined => {
  try {
    return path.split(/[?#]/, 1)[0]!.split("/").filter(Boolean).map(decodeURIComponent)
  } catch {
    return undefined
  }
}

const acceptsGroups = (qualified: string, parts: readonly string[]): boolean => {
  let index = 0
  for (const part of qualified.split("/").filter(Boolean)) {
    const actual = parts[index]
    if (isGroup(part)) {
      if (actual !== undefined && isGroup(actual)) {
        if (part !== actual) return false
        index++
      }
    } else if (part.startsWith("*")) {
      return !parts.slice(index).some(isGroup)
    } else if (actual !== undefined) {
      if (isGroup(actual)) return false
      index++
    }
  }
  return !parts.slice(index).some(isGroup)
}

// Recover captures only for an accepted branch. Optional segments try their
// consuming edge first. A failed suffix must backtrack to the epsilon edge.
const captures = (segments: readonly RouteSegment[], parts: readonly string[]): Readonly<Record<string, string>> | undefined => {
  const failed = new Set<string>()
  const visit = (si: number, pi: number): Readonly<Record<string, string>> | undefined => {
    const id = `${si}:${pi}`
    if (failed.has(id)) return undefined
    const segment = segments[si]
    if (!segment) return pi === parts.length ? {} : undefined
    if (segment.kind === "wildcard") {
      for (let end = parts.length; end >= pi + Number(segment.required); end--) {
        const suffix = visit(si + 1, end)
        if (suffix) return { "*": parts.slice(pi, end).join("/"), ...suffix }
      }
    } else {
      const value = parts[pi]
      if (value !== undefined && accepts(segment, value)) {
        const suffix = visit(si + 1, pi + 1)
        if (suffix) return segment.kind === "param" ? { [segment.name]: value, ...suffix } : suffix
      }
      if (segment.optional) {
        const suffix = visit(si + 1, pi)
        if (suffix) return suffix
      }
    }
    failed.add(id)
    return undefined
  }
  return visit(0, 0)
}

/** Return all matching branches within one owner in dispatch order. */
export const matchingRoutes = (table: RouteTable, path: string): { route: RouteEntry; params: ParsedRoute["params"] }[] => {
  const parts = pathParts(path)
  if (parts === undefined) return []
  const qualified = parts.some(isGroup) && table.routes.some((r) => r.qualifiedPattern !== undefined)
  const candidates = qualified ? table.routes.filter((r) => r.qualifiedPattern !== undefined && acceptsGroups(r.qualifiedPattern, parts)) : table.routes
  const actual = qualified ? parts.filter((part) => !isGroup(part)) : parts
  return concreteMatches(branches(candidates), actual).flatMap(({ branch }) => {
    const params = captures(branch.segments, actual)
    return params === undefined ? [] : [{ route: branch.route, params }]
  })
}

/** Avoid selecting a branch when the owner or registration state is ambiguous. */
export const parseRoute = (table: RouteTable, path: string, owner?: RouteOwner, when: RouteCondition = always): ParsedRoute | undefined => {
  if (table.issues?.some((issue) => !owner || !issue.owner || ownerKey(issue.owner) === ownerKey(owner))) return undefined
  const groups = byOwner(table.routes).filter((routes) => owner === undefined || ownerKey(routes[0]?.owner) === ownerKey(owner))
  let hit: ParsedRoute | undefined
  for (const routes of groups) {
    let free = when
    const prior = hit
    for (const { route, params } of matchingRoutes({ routes }, path)) {
      if (possible(both(free, active(route)))) {
        if (hit) return undefined
        hit = { routeId: route.id, pattern: route.pattern, params }
      }
      free = both(free, negate(active(route)))
      if (free.kind === "constant" && !free.value) break
    }
    if (hit !== prior && possible(free)) return undefined
  }
  return hit
}

/** Format a route pattern with concrete parameter values. */
export const formatRoute = (pattern: string, params: Readonly<Record<string, string>>): string => {
  const out: string[] = []
  for (const seg of parsePattern(pattern)) {
    if (seg.kind === "static") out.push(encodeURIComponent(seg.value))
    else if (seg.kind === "wildcard") {
      const val = params["*"] ?? ""
      if (seg.required && !val.split("/").some(Boolean)) throw new Error(`Missing required catch-all for pattern "${pattern}".`)
      if (val.length > 0) out.push(...val.split("/").map(encodeURIComponent))
    } else {
      const val = Object.hasOwn(params, seg.name) ? params[seg.name] : undefined
      if (val === undefined) {
        if (!seg.optional) throw new Error(`Missing required route param ":${seg.name}" for pattern "${pattern}".`)
      } else {
        out.push(encodeURIComponent(val))
      }
    }
  }
  return `/${out.join("/")}`
}
