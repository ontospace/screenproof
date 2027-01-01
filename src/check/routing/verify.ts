// P7 declarative RouteTable verifier (shadowing, ambiguity, auth-gate reachability, redirect allowlist, round-trip).
import { always, both, searchCondition } from "./condition"
import { isRouteReportClean, sameSegmentCount, shadowsEarlier } from "./rules"
import type { ParsedRoute, RoundTripCase, RoundTripReport, RouteEntry, RouteFinding, RouteReport, RouteTable } from "./types"

type Segment = { readonly kind: "static"; readonly value: string } | { readonly kind: "param"; readonly name: string; readonly optional: boolean } | { readonly kind: "wildcard" }

const splitPath = (raw: string): string[] => {
  const clean = raw.split("?")[0]?.split("#")[0] ?? raw
  return clean.split("/").filter((s) => s.length > 0)
}

const parsePattern = (pattern: string): Segment[] => {
  if (pattern === "/" || pattern === "") return []
  return splitPath(pattern).map((seg): Segment => {
    if (seg === "*" || seg.startsWith("*")) return { kind: "wildcard" }
    if (seg.startsWith(":")) {
      const optional = seg.endsWith("?")
      const name = optional ? seg.slice(1, -1) : seg.slice(1)
      return { kind: "param", name, optional }
    }
    return { kind: "static", value: seg }
  })
}

const matchSegments = (segments: readonly Segment[], pathParts: readonly string[]): Record<string, string> | undefined => {
  const params: Record<string, string> = {}
  let si = 0
  let pi = 0
  while (si < segments.length) {
    const seg = segments[si]
    if (seg === undefined) break
    if (seg.kind === "wildcard") {
      params["*"] = pathParts.slice(pi).map(decodeURIComponent).join("/")
      return params
    }
    const part = pathParts[pi]
    if (seg.kind === "static") {
      if (part === undefined || part !== seg.value) return undefined
      si += 1
      pi += 1
    } else if (part === undefined) {
      if (seg.optional) {
        si += 1
      } else {
        return undefined
      }
    } else {
      params[seg.name] = decodeURIComponent(part)
      si += 1
      pi += 1
    }
  }
  return pi === pathParts.length ? params : undefined
}

const isRouteGroup = (part: string): boolean => part.startsWith("(") && part.endsWith(")")

const qualifiedSegments = (pattern: string, pathParts: readonly string[]): readonly Segment[] | undefined => {
  const patternParts = splitPath(pattern)
  let index = 0
  for (const patternPart of patternParts) {
    const actual = pathParts[index]
    if (isRouteGroup(patternPart)) {
      if (actual !== undefined && isRouteGroup(actual)) {
        if (actual !== patternPart) return undefined
        index += 1
      }
    } else if (patternPart.startsWith("*")) {
      if (pathParts.slice(index).some(isRouteGroup)) return undefined
      index = pathParts.length
    } else if (actual !== undefined) {
      if (isRouteGroup(actual)) return undefined
      index += 1
    }
  }
  if (pathParts.slice(index).some(isRouteGroup)) return undefined
  return parsePattern(`/${patternParts.filter((part) => !isRouteGroup(part)).join("/")}`)
}

/** Parse a concrete URL path against a `RouteTable` in declaration order. */
export const parseRoute = (table: RouteTable, path: string): ParsedRoute | undefined => {
  const parts = splitPath(path)
  for (const route of table.routes) {
    const qualified = route.qualifiedPattern !== undefined && parts.some(isRouteGroup)
    const segments = qualified ? qualifiedSegments(route.qualifiedPattern!, parts) : parsePattern(route.pattern)
    if (segments === undefined) continue
    const params = matchSegments(segments, qualified ? parts.filter((part) => !isRouteGroup(part)) : parts)
    if (params !== undefined) return { routeId: route.id, pattern: route.pattern, params }
  }
  return undefined
}

/** Format a route pattern with concrete parameter values. */
export const formatRoute = (pattern: string, params: Readonly<Record<string, string>>): string => {
  const segs = parsePattern(pattern)
  if (segs.length === 0) return "/"
  const out: string[] = []
  for (const seg of segs) {
    if (seg.kind === "static") out.push(seg.value)
    else if (seg.kind === "wildcard") {
      const val = params["*"] ?? ""
      if (val.length > 0) out.push(...val.split("/").map(encodeURIComponent))
    } else {
      const val = params[seg.name]
      if (val === undefined) {
        if (!seg.optional) throw new Error(`Missing required route param ":${seg.name}" for pattern "${pattern}".`)
      } else {
        out.push(encodeURIComponent(val))
      }
    }
  }
  return `/${out.join("/")}`
}

const minLen = (segs: readonly Segment[]): number => segs.filter((s) => s.kind === "static" || (s.kind === "param" && !s.optional)).length
const hasWildcard = (segs: readonly Segment[]): boolean => segs.some((s) => s.kind === "wildcard")

const patternsOverlap = (a: readonly Segment[], b: readonly Segment[]): boolean => {
  const aWild = hasWildcard(a)
  const bWild = hasWildcard(b)
  if (!aWild && !bWild) {
    const aMin = minLen(a)
    const bMin = minLen(b)
    if (a.length < bMin || b.length < aMin) return false
  }
  const limit = Math.max(a.length, b.length)
  for (let i = 0; i < limit; i += 1) {
    const sa = a[i]
    const sb = b[i]
    if (sa?.kind === "wildcard" || sb?.kind === "wildcard") return true
    if (sa === undefined && sb !== undefined) return sb.kind === "param" && sb.optional
    if (sb === undefined && sa !== undefined) return sa.kind === "param" && sa.optional
    if (sa?.kind === "static" && sb?.kind === "static" && sa.value !== sb.value) return false
  }
  return true
}

const subsumes = (earlier: readonly Segment[], later: readonly Segment[]): boolean => {
  for (let i = 0; i < Math.max(earlier.length, later.length); i += 1) {
    const se = earlier[i]
    const sl = later[i]
    if (se?.kind === "wildcard") return true
    if (se === undefined) return sl === undefined || (sl.kind === "param" && sl.optional)
    if (sl === undefined) return se.kind === "param" && se.optional
    if (se.kind === "static") {
      if (sl.kind !== "static" || sl.value !== se.value) return false
    } else if (sl.kind === "wildcard") {
      return false
    }
  }
  return true
}

const isExactSameShape = (a: readonly Segment[], b: readonly Segment[]): boolean => {
  if (!sameSegmentCount(a.length, b.length)) return false
  for (let i = 0; i < a.length; i += 1) {
    const sa = a[i]
    const sb = b[i]
    if (sa === undefined || sb === undefined) return false
    if (sa.kind !== sb.kind) return false
    if (sa.kind === "static" && sb.kind === "static" && sa.value !== sb.value) return false
  }
  return true
}

const isExternalUrl = (target: string): boolean => /^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(target) || target.startsWith("//")

const checkRedirectTarget = (
  route: RouteEntry,
  target: string,
  kind: "redirectTo" | "authRedirect",
  routeById: ReadonlyMap<string, RouteEntry>,
  table: RouteTable,
  findings: RouteFinding[]
): void => {
  if (target.toLowerCase().startsWith("javascript:") || target.toLowerCase().startsWith("data:")) {
    findings.push({
      severity: "error",
      code: "disallowed-redirect",
      routeId: route.id,
      message: `Route "${route.id}" ${kind} uses unsafe scheme "${target}".`,
    })
    return
  }
  if (isExternalUrl(target)) {
    const allowed = table.allowedRedirectOrigins ?? []
    const ok = allowed.some((origin) => target === origin || target.startsWith(`${origin}/`) || target.startsWith(`${origin}?`))
    if (!ok) {
      findings.push({
        severity: "error",
        code: "disallowed-redirect",
        routeId: route.id,
        message: `Route "${route.id}" ${kind} "${target}" is not in allowedRedirectOrigins.`,
      })
    }
    return
  }
  // Internal target: either a routeId or a path matching an existing route.
  const matched = routeById.has(target) ? undefined : parseRoute(table, target)
  const targetRoute = routeById.get(target) ?? (matched !== undefined ? routeById.get(matched.routeId) : undefined)
  if (targetRoute === undefined) {
    findings.push({
      severity: "error",
      code: "dangling-redirect",
      routeId: route.id,
      message: `Route "${route.id}" ${kind} "${target}" does not match any declared route.`,
    })
    return
  }
  if (kind === "authRedirect" && targetRoute.requiresAuth === true) {
    findings.push({
      severity: "error",
      code: "protected-auth-target",
      routeId: route.id,
      message: `Protected route "${route.id}" authRedirect targets "${targetRoute.id}" which also requires auth.`,
    })
  }
}

const isFileSystemRoute = (route: RouteEntry): boolean => route.id.startsWith("nextjs-app:") || route.id.startsWith("nextjs-pages:") || route.id.startsWith("expo-router:")

const segmentSpecificity = (seg: Segment): number => {
  if (seg.kind === "static") return 3
  if (seg.kind === "param") return seg.optional ? 1 : 2
  return 0
}

/** Return true when two file-system routes differ at their first non-equal segment by specificity (static > param > wildcard). */
const hasClearFsPrecedence = (a: readonly Segment[], b: readonly Segment[]): boolean => {
  const limit = Math.min(a.length, b.length)
  for (let i = 0; i < limit; i += 1) {
    const sa = a[i]
    const sb = b[i]
    if (sa === undefined || sb === undefined) return false
    const ra = segmentSpecificity(sa)
    const rb = segmentSpecificity(sb)
    if (ra !== rb) return true
    if (sa.kind === "static" && sb.kind === "static" && sa.value !== sb.value) return false
  }
  return false
}

/** Verify P7 declarative RouteTable for ambiguity, shadowing, auth-gate reachability, redirect allowlist, and cycles. */
export const verifyRouteTable = (table: RouteTable): RouteReport => {
  const findings: RouteFinding[] = []
  const routeById = new Map<string, RouteEntry>()
  const parsed = table.routes.map((r) => ({ route: r, segs: parsePattern(r.pattern) }))

  for (const r of table.routes) {
    if (routeById.has(r.id)) {
      findings.push({ severity: "error", code: "duplicate-route", routeId: r.id, message: `Duplicate route id "${r.id}".` })
    }
    routeById.set(r.id, r)
  }

  // Pairwise shadowing / ambiguity analysis.
  for (let i = 0; i < parsed.length; i += 1) {
    const a = parsed[i]
    if (a === undefined) continue
    for (let j = i + 1; j < parsed.length; j += 1) {
      const b = parsed[j]
      if (b === undefined) continue
      if (!shadowsEarlier(i, j)) continue
      if (isFileSystemRoute(a.route) && isFileSystemRoute(b.route) && hasClearFsPrecedence(a.segs, b.segs)) continue
      if (
        (a.route.activeWhen !== undefined || b.route.activeWhen !== undefined) &&
        searchCondition(both(a.route.activeWhen ?? always, b.route.activeWhen ?? always)).status === "unsat"
      )
        continue
      if (isExactSameShape(a.segs, b.segs)) {
        findings.push({
          severity: "error",
          code: "duplicate-route",
          routeId: b.route.id,
          message: `Route "${b.route.id}" (${b.route.pattern}) duplicates earlier route "${a.route.id}" (${a.route.pattern}).`,
        })
      } else if (subsumes(a.segs, b.segs)) {
        findings.push({
          severity: "error",
          code: "route-shadowed",
          routeId: b.route.id,
          message: `Route "${b.route.id}" (${b.route.pattern}) is completely shadowed by earlier route "${a.route.id}" (${a.route.pattern}).`,
        })
      } else if (patternsOverlap(a.segs, b.segs)) {
        findings.push({
          severity: "warning",
          code: "route-ambiguous",
          routeId: b.route.id,
          message: `Route "${b.route.id}" (${b.route.pattern}) overlaps earlier route "${a.route.id}" (${a.route.pattern}); order-dependent match.`,
        })
      }
    }
  }

  // Auth-gate reachability & redirect allowlist.
  const redirectGraph = new Map<string, string>()
  for (const route of table.routes) {
    if (route.redirectTo !== undefined) {
      checkRedirectTarget(route, route.redirectTo, "redirectTo", routeById, table, findings)
      const dest = routeById.get(route.redirectTo)?.id ?? parseRoute(table, route.redirectTo)?.routeId
      if (dest !== undefined) redirectGraph.set(route.id, dest)
    }
    if (route.requiresAuth === true) {
      const authTarget = route.authRedirect ?? table.loginRouteId
      if (authTarget === undefined) {
        findings.push({
          severity: "error",
          code: "unreachable-auth-gate",
          routeId: route.id,
          message: `Protected route "${route.id}" has no authRedirect or table loginRouteId.`,
        })
      } else {
        checkRedirectTarget(route, authTarget, "authRedirect", routeById, table, findings)
      }
    }
  }

  // Redirect cycle check.
  for (const route of table.routes) {
    const seen = new Set<string>([route.id])
    let cur = redirectGraph.get(route.id)
    while (cur !== undefined) {
      if (seen.has(cur)) {
        findings.push({
          severity: "error",
          code: "redirect-cycle",
          routeId: route.id,
          message: `Redirect cycle detected starting at "${route.id}" through "${cur}".`,
        })
        break
      }
      seen.add(cur)
      cur = redirectGraph.get(cur)
    }
  }

  const errorCount = findings.filter((f) => f.severity === "error").length
  return { ok: isRouteReportClean(errorCount), findings }
}

/** Property helper confirming `parse(format(route, params)) == { routeId, params }`. */
export const verifyRouteRoundTrip = (table: RouteTable, cases: readonly RoundTripCase[]): RoundTripReport => {
  const findings: RouteFinding[] = []
  const routeById = new Map<string, RouteEntry>()
  for (const r of table.routes) routeById.set(r.id, r)

  for (const c of cases) {
    const route = routeById.get(c.routeId)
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
    const parsed = parseRoute(table, formatted)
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
    checkedCount: cases.length,
    findings,
  }
}
