// Type contracts for P7 declarative RouteTable verifier.
import type { RouteCondition } from "./condition"

/** One declarative route entry evaluated in table order. */
export interface RouteEntry {
  readonly id: string
  readonly pattern: string
  readonly requiresAuth?: boolean
  readonly authRedirect?: string
  readonly redirectTo?: string
  readonly isAuthPage?: boolean
  /** Group-qualified path. A group changes route identity but is absent from the public URL. */
  readonly routeGroup?: string
  readonly qualifiedPattern?: string
  readonly groupGated?: boolean
  /** Conditions under which the router registers this route. */
  readonly activeWhen?: RouteCondition
}

/** Complete declarative route table with redirect allowlist configuration. */
export interface RouteTable {
  readonly routes: readonly RouteEntry[]
  readonly allowedRedirectOrigins?: readonly string[]
  readonly loginRouteId?: string
}

/** Result of parsing a concrete path against a route table. */
export interface ParsedRoute {
  readonly routeId: string
  readonly pattern: string
  readonly params: Readonly<Record<string, string>>
}

/** Machine-readable finding codes emitted by route verification. */
export type RouteFindingCode =
  | "duplicate-route"
  | "route-shadowed"
  | "route-ambiguous"
  | "unreachable-auth-gate"
  | "protected-auth-target"
  | "disallowed-redirect"
  | "dangling-redirect"
  | "redirect-cycle"
  | "round-trip-mismatch"

/** One route verification finding. */
export interface RouteFinding {
  readonly severity: "error" | "warning"
  readonly code: RouteFindingCode
  readonly routeId: string
  readonly message: string
}

/** Result of `verifyRouteTable`. */
export interface RouteReport {
  readonly ok: boolean
  readonly findings: readonly RouteFinding[]
}

/** One round-trip property case verifying `parse(format(route, params)) == { routeId, params }`. */
export interface RoundTripCase {
  readonly routeId: string
  readonly params: Readonly<Record<string, string>>
}

/** Result of `verifyRouteRoundTrip`. */
export interface RoundTripReport {
  readonly ok: boolean
  readonly checkedCount: number
  readonly findings: readonly RouteFinding[]
}
