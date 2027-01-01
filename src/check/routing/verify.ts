// P7 route language, dispatch, auth, redirect and round-trip checks.
import { always, both, negate, never, type RouteCondition } from "./condition"
import { active, checkDispatch, possible } from "./dispatch"
import { byOwner, ownerKey } from "./machine"
import { formatRoute, matchingRoutes, parseRoute } from "./paths"
import { isRouteReportClean } from "./rules"
import type { RoundTripCase, RoundTripReport, RouteEntry, RouteFinding, RouteReport, RouteTable } from "./types"

export { parseRoute, formatRoute }

interface Redirect {
  readonly to: RouteEntry
  readonly when: RouteCondition
}

const checkTarget = (
  route: RouteEntry,
  target: string,
  kind: "redirectTo" | "authRedirect",
  byId: ReadonlyMap<string, RouteEntry>,
  table: RouteTable,
  findings: RouteFinding[],
  reachable: RouteCondition = active(route)
): Redirect[] => {
  const routeId = route.id
  if (target.toLowerCase().startsWith("javascript:") || target.toLowerCase().startsWith("data:")) {
    findings.push({ severity: "error", code: "disallowed-redirect", routeId, message: `Route "${route.id}" ${kind} uses unsafe scheme "${target}".` })
    return []
  }
  if (/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(target) || target.startsWith("//")) {
    const allowed = table.allowedRedirectOrigins ?? []
    if (!allowed.some((origin) => target === origin || target.startsWith(`${origin}/`) || target.startsWith(`${origin}?`))) {
      findings.push({
        severity: "error",
        code: "disallowed-redirect",
        routeId,
        message: `Route "${route.id}" ${kind} "${target}" is not in allowedRedirectOrigins.`,
      })
    }
    return []
  }

  const direct = byId.get(target)
  const candidates = direct ? [direct] : matchingRoutes(table, target).map((hit) => hit.route)
  const edges: Redirect[] = []
  let free = reachable
  for (const to of candidates) {
    const when = both(free, active(to))
    free = both(free, negate(active(to)))
    if (!possible(when)) continue
    edges.push({ to, when })
    if (kind === "authRedirect" && to.requiresAuth) {
      findings.push({
        severity: "error",
        code: "protected-auth-target",
        routeId,
        relatedRouteId: to.id,
        message: `Protected route "${route.id}" authRedirect targets "${to.id}" which also requires auth.`,
      })
    }
  }
  if (possible(free)) {
    findings.push({
      severity: "error",
      code: "dangling-redirect",
      routeId,
      witness: target,
      message: `Route "${route.id}" ${kind} "${target}" does not match an active route in this router.`,
    })
  }
  return edges
}

const cycleFrom = (route: RouteEntry, graph: ReadonlyMap<RouteEntry, Redirect[]>): RouteEntry | undefined => {
  const stack = [{ node: route, seen: new Set<RouteEntry>(), guard: always }]
  while (stack.length > 0) {
    const { node, seen, guard } = stack.pop()!
    if (seen.has(node)) return node
    const next = new Set(seen).add(node)
    for (const edge of graph.get(node) ?? []) {
      const when = both(guard, edge.when)
      if (possible(when)) stack.push({ node: edge.to, seen: next, guard: when })
    }
  }
  return undefined
}

const verifyOwner = (table: RouteTable) => {
  const { winners, findings, stateCount } = checkDispatch(table.routes)
  const byId = new Map<string, RouteEntry>()
  for (const route of table.routes) {
    if (byId.has(route.id)) {
      findings.push({ severity: "error", code: "duplicate-route", routeId: route.id, message: `Duplicate route id "${route.id}".` })
    }
    byId.set(route.id, route)
  }

  const redirects = new Map<RouteEntry, Redirect[]>()
  for (const route of table.routes) {
    if (route.redirectTo !== undefined) {
      const edges = checkTarget(route, route.redirectTo, "redirectTo", byId, table, findings, winners.get(route) ?? never)
      if (edges.length) redirects.set(route, edges)
    }
    if (route.requiresAuth) {
      const authTarget = route.authRedirect ?? table.loginRouteId
      if (authTarget === undefined) {
        findings.push({ severity: "error", code: "unreachable-auth-gate", routeId: route.id, message: `Protected route "${route.id}" has no authRedirect or table loginRouteId.` })
      } else checkTarget(route, authTarget, "authRedirect", byId, table, findings)
    }
  }
  for (const route of redirects.keys()) {
    const cycle = cycleFrom(route, redirects)
    if (cycle) {
      findings.push({
        severity: "error",
        code: "redirect-cycle",
        routeId: route.id,
        relatedRouteId: cycle.id,
        message: `Redirect cycle detected starting at "${route.id}" through "${cycle.id}".`,
      })
    }
  }
  return { findings, stateCount }
}

const registrationIssues = (table: RouteTable): RouteFinding[] =>
  (table.issues ?? []).map((issue) => ({
    severity: "inconclusive",
    code: "incomplete-router",
    routeId: issue.line === undefined ? issue.file : `${issue.file}:${issue.line}`,
    message: issue.reason,
  }))

/** Verify each entry point independently, including redirect resolution. */
export const verifyRouteTable = (table: RouteTable): RouteReport => {
  const findings = registrationIssues(table)
  const inconclusive = findings.length > 0
  const affected = new Set(table.issues?.map((issue) => ownerKey(issue.owner)))
  let stateCount = 0
  for (const routes of byOwner(table.routes)) {
    const report = verifyOwner({ ...table, routes })
    const incomplete = affected.has(ownerKey()) || affected.has(ownerKey(routes[0]!.owner))
    stateCount += report.stateCount
    for (const finding of report.findings) {
      findings.push(
        incomplete
          ? {
              ...finding,
              severity: "inconclusive",
              message: `Only the known registrations were checked. ${finding.message}${finding.code === "redirect-cycle" ? " Another route can change this redirect." : ""}`,
            }
          : finding
      )
    }
  }
  return {
    ok: !inconclusive && isRouteReportClean(findings.filter((f) => f.severity === "error").length),
    inconclusive,
    findings,
    stateCount,
  }
}

/** Property helper confirming `parse(format(route, params)) == { routeId, params }`. */
export const verifyRouteRoundTrip = (table: RouteTable, cases: readonly RoundTripCase[]): RoundTripReport => {
  const findings: RouteFinding[] = []
  const byId = Map.groupBy(table.routes, (route) => route.id)
  const scopes = Map.groupBy(table.routes, (route) => ownerKey(route.owner))
  let checkedCount = 0

  for (const c of cases) {
    const candidates = byId.get(c.routeId) ?? []
    const owners = new Set(candidates.map((r) => ownerKey(r.owner)))
    if (!c.owner && owners.size > 1) {
      findings.push({
        severity: "inconclusive",
        code: "ambiguous-route-owner",
        routeId: c.routeId,
        message: `Multiple routers declare "${c.routeId}". Specify the owner for this round trip.`,
      })
      continue
    }
    const owner = c.owner ?? candidates[0]?.owner
    const key = ownerKey(owner)
    const missing = table.issues?.filter((i) => !i.owner || ownerKey(i.owner) === key || (!c.owner && !candidates.length))
    if (missing?.length) {
      findings.push({
        severity: "inconclusive",
        code: "incomplete-router",
        routeId: c.routeId,
        message: `Could not check "${c.routeId}". ${missing.map((issue) => issue.reason).join(" ")}`,
      })
      continue
    }
    checkedCount++
    const matching = candidates.filter((r) => ownerKey(r.owner) === key)
    if (matching.length > 1) {
      findings.push({ severity: "error", code: "duplicate-route", routeId: c.routeId, message: `Duplicate route id "${c.routeId}" in the selected router.` })
      continue
    }
    const [route] = matching
    if (route === undefined) {
      findings.push({ severity: "error", code: "round-trip-mismatch", routeId: c.routeId, message: `Unknown route "${c.routeId}".` })
      continue
    }
    let formatted: string
    try {
      formatted = formatRoute(route.pattern, c.params)
    } catch (err) {
      findings.push({
        severity: "error",
        code: "round-trip-mismatch",
        routeId: c.routeId,
        message: err instanceof Error ? err.message : String(err),
      })
      continue
    }
    const parsed = parseRoute({ routes: scopes.get(key)! }, formatted, owner, active(route))
    if (parsed === undefined || parsed.routeId !== c.routeId) {
      findings.push({
        severity: "error",
        code: "round-trip-mismatch",
        routeId: c.routeId,
        message: `Round-trip failed for "${c.routeId}": formatted "${formatted}" parsed as "${parsed?.routeId ?? "none"}".`,
      })
      continue
    }
    for (const [k, v] of Object.entries(c.params)) {
      if (parsed.params[k] !== v) {
        findings.push({
          severity: "error",
          code: "round-trip-mismatch",
          routeId: c.routeId,
          message: `Round-trip param mismatch for "${c.routeId}" key "${k}": expected "${v}", got "${parsed.params[k] ?? "undefined"}".`,
        })
      }
    }
  }

  return {
    ok: isRouteReportClean(findings.length),
    inconclusive: checkedCount !== cases.length,
    checkedCount,
    findings,
  }
}
