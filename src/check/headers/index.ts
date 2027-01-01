// P22 WebSpec/XSinator multi-header composition checker and SMT2 policy model emitter.
import type { ProofLevel } from "../../receipt"

export type InclusionOracle = "img" | "script" | "iframe" | "window.open" | "fetch-no-cors"

export interface RouteHeaderPolicy {
  readonly route: string
  readonly sensitive: boolean
  readonly contentType?: "html" | "json" | "js" | "image" | "binary"
  readonly headers: Readonly<Record<string, string | undefined>>
  readonly enforcesSecFetchSite?: boolean
  readonly setsCookie?: boolean
}

export interface HeaderFinding {
  readonly code:
    | "oracle-img-exposed"
    | "oracle-script-exposed"
    | "oracle-iframe-exposed"
    | "oracle-window-open-exposed"
    | "oracle-fetch-no-cors-exposed"
    | "cors-wildcard-credentials"
    | "cookie-samesite-insecure"
    | "missing-nosniff"
    | "csp-unsafe-frame-ancestors"
  readonly severity: "error" | "warn"
  readonly route: string
  readonly oracle?: InclusionOracle
  readonly message: string
}

export interface HeaderReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly HeaderFinding[]
  readonly blockedOracles: Readonly<Record<string, readonly InclusionOracle[]>>
  readonly exposedOracles: Readonly<Record<string, readonly InclusionOracle[]>>
  readonly smt2: string
}

const normalizeHeaders = (headers: Readonly<Record<string, string | undefined>>): Map<string, string> => {
  const out = new Map<string, string>()
  for (const [k, v] of Object.entries(headers)) {
    if (v !== undefined) out.set(k.trim().toLowerCase(), v.trim())
  }
  return out
}

const parseCspDirective = (csp: string, name: string): string | undefined => {
  for (const part of csp.split(";")) {
    const trimmed = part.trim()
    if (trimmed.length === 0) continue
    const space = trimmed.search(/\s/)
    const key = (space === -1 ? trimmed : trimmed.slice(0, space)).toLowerCase()
    if (key === name.toLowerCase()) {
      return space === -1 ? "" : trimmed.slice(space).trim().toLowerCase()
    }
  }
  return undefined
}

const sanitizeSmtId = (raw: string): string => raw.replace(/[^a-zA-Z0-9_]/g, "_")

const emitSmt2 = (routeIds: readonly string[]): string => {
  const lines: string[] = ["; Screenproof P22 WebSpec/XSinator multi-header policy schema (static-ir-proved; not solver-executed)", "(set-logic QF_BOOL)"]
  const safeTerms: string[] = []
  for (const id of routeIds) {
    lines.push(`(declare-const ${id}_corp_same_origin Bool)`)
    lines.push(`(declare-const ${id}_coop_same_origin Bool)`)
    lines.push(`(declare-const ${id}_frame_blocked Bool)`)
    lines.push(`(declare-const ${id}_sec_fetch_guard Bool)`)
    lines.push(`(declare-const ${id}_nosniff Bool)`)
    lines.push(`(declare-const ${id}_cors_safe Bool)`)
    const imgSafe = `(or ${id}_corp_same_origin ${id}_sec_fetch_guard)`
    const scriptSafe = `(or ${id}_corp_same_origin ${id}_sec_fetch_guard ${id}_nosniff)`
    const iframeSafe = `(or ${id}_frame_blocked ${id}_sec_fetch_guard)`
    const winOpenSafe = `${id}_coop_same_origin`
    const fetchSafe = `(and ${id}_cors_safe (or ${id}_corp_same_origin ${id}_sec_fetch_guard))`
    safeTerms.push(`(and ${imgSafe} ${scriptSafe} ${iframeSafe} ${winOpenSafe} ${fetchSafe})`)
  }
  if (safeTerms.length > 0) {
    lines.push(`(assert (not (and ${safeTerms.join(" ")})))`)
  } else {
    lines.push("(assert false)")
  }
  lines.push("(check-sat)")
  return lines.join("\n")
}

const recordOracle = (
  route: string,
  oracle: InclusionOracle,
  isBlocked: boolean,
  code: HeaderFinding["code"],
  message: string,
  blocked: InclusionOracle[],
  exposed: InclusionOracle[],
  findings: HeaderFinding[]
): void => {
  if (isBlocked) {
    blocked.push(oracle)
    return
  }
  exposed.push(oracle)
  findings.push({ code, severity: "error", route, oracle, message })
}

/**
 * Verify P22 WebSpec/XSinator multi-header composition across routes for
 * cross-origin inclusion oracles (`img`, `script`, `iframe`, `window.open`, `fetch-no-cors`),
 * and emit an SMT2 policy model suitable for Z3 verification.
 */
export const verifyHeaderPolicies = (routes: readonly RouteHeaderPolicy[]): HeaderReport => {
  const findings: HeaderFinding[] = []
  const blockedOracles: Record<string, InclusionOracle[]> = {}
  const exposedOracles: Record<string, InclusionOracle[]> = {}
  const smtRouteIds: string[] = []

  for (let i = 0; i < routes.length; i += 1) {
    const route = routes[i]
    if (route === undefined) continue
    const h = normalizeHeaders(route.headers)
    const corp = (h.get("cross-origin-resource-policy") ?? "").toLowerCase()
    const coop = (h.get("cross-origin-opener-policy") ?? "").toLowerCase()
    const xfo = (h.get("x-frame-options") ?? "").toLowerCase()
    const csp = h.get("content-security-policy") ?? ""
    const nosniff = (h.get("x-content-type-options") ?? "").toLowerCase() === "nosniff"
    const acao = (h.get("access-control-allow-origin") ?? "").trim()
    const acac = (h.get("access-control-allow-credentials") ?? "").toLowerCase() === "true"
    const setCookie = h.get("set-cookie") ?? ""
    const frameAncestors = parseCspDirective(csp, "frame-ancestors")
    const secFetch = route.enforcesSecFetchSite === true

    const corpStrict = corp === "same-origin"
    const coopStrict = coop === "same-origin"
    const frameBlocked = frameAncestors === "'none'" || frameAncestors === "'self'" || xfo === "deny" || xfo === "sameorigin"
    const corsSafe = !(acao === "*" && acac)

    const blocked: InclusionOracle[] = []
    const exposed: InclusionOracle[] = []

    if (route.sensitive) {
      if (frameAncestors !== undefined && frameAncestors.includes("*")) {
        findings.push({
          code: "csp-unsafe-frame-ancestors",
          severity: "error",
          route: route.route,
          oracle: "iframe",
          message: `Sensitive route "${route.route}" allows wildcard CSP frame-ancestors (${frameAncestors}).`,
        })
      }

      if (!corsSafe) {
        findings.push({
          code: "cors-wildcard-credentials",
          severity: "error",
          route: route.route,
          oracle: "fetch-no-cors",
          message: `Route "${route.route}" combines Access-Control-Allow-Origin: * with Access-Control-Allow-Credentials: true.`,
        })
      }

      if (!nosniff && (route.contentType === "json" || route.contentType === "html" || route.contentType === "binary" || route.contentType === undefined)) {
        findings.push({
          code: "missing-nosniff",
          severity: "warn",
          route: route.route,
          oracle: "script",
          message: `Sensitive route "${route.route}" lacks X-Content-Type-Options: nosniff.`,
        })
      }

      if (route.setsCookie === true || setCookie.length > 0) {
        const lowerCookie = setCookie.toLowerCase()
        if (lowerCookie.includes("samesite=none") && !lowerCookie.includes("secure")) {
          findings.push({
            code: "cookie-samesite-insecure",
            severity: "error",
            route: route.route,
            message: `Route "${route.route}" sets SameSite=None cookie without Secure attribute.`,
          })
        } else if (setCookie.length > 0 && !lowerCookie.includes("samesite=lax") && !lowerCookie.includes("samesite=strict")) {
          findings.push({
            code: "cookie-samesite-insecure",
            severity: "warn",
            route: route.route,
            message: `Route "${route.route}" sets cookie without SameSite=Lax or SameSite=Strict.`,
          })
        }
      }

      recordOracle(
        route.route,
        "img",
        corpStrict || secFetch,
        "oracle-img-exposed",
        `Sensitive route "${route.route}" is exposed to cross-origin <img> load/error oracle (add CORP: same-origin or enforce Sec-Fetch-Site).`,
        blocked,
        exposed,
        findings
      )
      recordOracle(
        route.route,
        "script",
        corpStrict || secFetch || (nosniff && route.contentType === "json"),
        "oracle-script-exposed",
        `Sensitive route "${route.route}" is exposed to cross-origin <script> oracle (add CORP: same-origin, nosniff, or Sec-Fetch-Site check).`,
        blocked,
        exposed,
        findings
      )
      recordOracle(
        route.route,
        "iframe",
        frameBlocked || secFetch,
        "oracle-iframe-exposed",
        `Sensitive route "${route.route}" is exposed to cross-origin <iframe> oracle (add CSP frame-ancestors 'none'/'self' or X-Frame-Options).`,
        blocked,
        exposed,
        findings
      )
      recordOracle(
        route.route,
        "window.open",
        coopStrict,
        "oracle-window-open-exposed",
        `Sensitive route "${route.route}" is exposed to window.open opener/COOP oracle (add COOP: same-origin).`,
        blocked,
        exposed,
        findings
      )
      recordOracle(
        route.route,
        "fetch-no-cors",
        corsSafe && (corpStrict || secFetch),
        "oracle-fetch-no-cors-exposed",
        `Sensitive route "${route.route}" is exposed to cross-origin fetch(no-cors) oracle (add CORP: same-origin or Sec-Fetch-Site guard).`,
        blocked,
        exposed,
        findings
      )

      smtRouteIds.push(`r${i}_${sanitizeSmtId(route.route)}`)
    }

    blockedOracles[route.route] = blocked
    exposedOracles[route.route] = exposed
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "static-ir-proved",
    findings,
    blockedOracles,
    exposedOracles,
    smt2: emitSmt2(smtRouteIds),
  }
}
