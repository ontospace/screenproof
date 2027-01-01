// Type contracts for P7 declarative RouteTable verifier.
import type { RouteCondition } from "./condition"

/** One segment of a route pattern. `group` is an Expo route group, which is absent from the public URL. */
export type RouteSegment =
  | { readonly kind: "static"; readonly value: string; readonly optional?: boolean }
  | { readonly kind: "group"; readonly value: string }
  | { readonly kind: "param"; readonly name: string; readonly optional: boolean }
  /** `required` means that the wildcard needs at least one path segment. */
  | { readonly kind: "wildcard"; readonly required?: boolean }

/** One declarative route entry evaluated in table order. */
export interface RouteEntry {
  readonly id: string
  readonly pattern: string
  /** Structured form of `pattern`. Extractors supply it. Without it, `pattern` is split at `/`. */
  readonly segments?: readonly RouteSegment[]
  readonly requiresAuth?: boolean
  readonly authRedirect?: string
  readonly redirectTo?: string
  readonly isAuthPage?: boolean
  /** Group-qualified path. A group changes route identity but is absent from the public URL. */
  readonly routeGroup?: string
  readonly qualifiedPattern?: string
  /** Structured form of `qualifiedPattern`, with its groups. */
  readonly qualifiedSegments?: readonly RouteSegment[]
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
