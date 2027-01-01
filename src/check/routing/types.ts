// Type contracts for P7 declarative RouteTable verifier.
import type { RouteCondition } from "./condition"

/** Independent URL matcher. Next's App and Pages directories can share a root. */
export interface RouteOwner {
  readonly kind: "declarative" | "angular" | "react-router" | "nextjs" | "expo-router"
  readonly root: string
  /** Parallel outlets render simultaneously, each with its own choice of page. */
  readonly slot?: string
}

export type RouteSegment =
  | { readonly kind: "static"; readonly value: string; readonly optional: boolean; readonly sensitive: boolean }
  | { readonly kind: "param"; readonly name: string; readonly optional: boolean }
  | { readonly kind: "wildcard"; readonly required: boolean }

/** One declarative route entry evaluated in table order. */
export interface RouteEntry {
  readonly id: string
  readonly pattern: string
  readonly owner?: RouteOwner
  /** Lowered segments preserve inherited case rules and required catch-alls. */
  readonly segments?: readonly RouteSegment[]
  readonly index?: boolean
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

export interface RouteIssue {
  readonly owner?: RouteOwner
  readonly file: string
  readonly line?: number
  readonly reason: string
}

/** Keep coverage gaps attached when consumers pass on an extracted table. */
export interface RouteTable {
  readonly routes: readonly RouteEntry[]
  readonly issues?: readonly RouteIssue[]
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
  | "incomplete-router"
  | "ambiguous-route-owner"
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
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: RouteFindingCode
  readonly routeId: string
  readonly message: string
  /** Concrete request accepted by the competing routes. */
  readonly witness?: string
  readonly relatedRouteId?: string
}

/** Result of `verifyRouteTable`. */
export interface RouteReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly findings: readonly RouteFinding[]
  readonly stateCount: number
}

/** One round-trip property case verifying `parse(format(route, params)) == { routeId, params }`. */
export interface RoundTripCase {
  readonly routeId: string
  /** Select the application and outlet when more than one router uses this ID. */
  readonly owner?: RouteOwner
  readonly params: Readonly<Record<string, string>>
}

/** Result of `verifyRouteRoundTrip`. */
export interface RoundTripReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  /** Cases with a definite result. Unresolved registrations and owners are excluded. */
  readonly checkedCount: number
  readonly findings: readonly RouteFinding[]
}
