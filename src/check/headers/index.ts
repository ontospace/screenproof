// lemmascript-exempt(io-adapter): P22 WebSpec/XSinator multi-header composition checker and SMT2 policy model emitter.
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

const emitSmt2 = (routes: readonly { route: string; id: string; corp: boolean; coop: boolean; frameBlocked: boolean; secFetch: boolean; nosniff: boolean; corsSafe: boolean }[]): string => {
  const lines: string[] = [
    "; Screenproof P22 WebSpec/XSinator multi-header composition model",
    "(set-logic QF_BOOL)",
  ]
  const exposedTerms: string[] = []
  for (const r of routes) {
    lines.push(`(declare-const ${r.id}_corp_same_origin Bool)`)
    lines.push(`(declare-const ${r.id}_coop_same_origin Bool)`)
    lines.push(`(declare-const ${r.id}_frame_blocked Bool)`)
    lines.push(`(declare-const ${r.id}_sec_fetch_guard Bool)`)
    lines.push(`(declare-const ${r.id}_nosniff Bool)`)
    lines.push(`(declare-const ${r.id}_cors_safe Bool)`)
    lines.push(`(assert (= ${r.id}_corp_same_origin ${r.corp ? "true" : "false"}))`)
    lines.push(`(assert (= ${r.id}_coop_same_origin ${r.coop ? "true" : "false"}))`)
    lines.push(`(assert (= ${r.id}_frame_blocked ${r.frameBlocked ? "true" : "false"}))`)
    lines.push(`(assert (= ${r.id}_sec_fetch_guard ${r.secFetch ? "true" : "false"}))`)
    lines.push(`(assert (= ${r.id}_nosniff ${r.nosniff ? "true" : "false"}))`)
    lines.push(`(assert (= ${r.id}_cors_safe ${r.corsSafe ? "true" : "false"}))`)
    const imgExposed = `(not (or ${r.id}_corp_same_origin ${r.id}_sec_fetch_guard))`
    const scriptExposed = `(not (or ${r.id}_corp_same_origin ${r.id}_sec_fetch_guard ${r.id}_nosniff))`
    const iframeExposed = `(not (or ${r.id}_frame_blocked ${r.id}_sec_fetch_guard))`
    const winOpenExposed = `(not ${r.id}_coop_same_origin)`
    const fetchExposed = `(not (and ${r.id}_cors_safe (or ${r.id}_corp_same_origin ${r.id}_sec_fetch_guard)))`
    exposedTerms.push(imgExposed, scriptExposed, iframeExposed, winOpenExposed, fetchExposed)
  }
  if (exposedTerms.length > 0) {
    lines.push(`(assert (or ${exposedTerms.join(" ")}))`)
  } else {
    lines.push("(assert false)")
  }
  lines.push("(check-sat)")
  return lines.join("\n")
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
  const smtEntries: { route: string; id: string; corp: boolean; coop: boolean; frameBlocked: boolean; secFetch: boolean; nosniff: boolean; corsSafe: boolean }[] = []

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
    const secFetch = route.enforcesSecFetchSite === true || (h.get("vary") ?? "").toLowerCase().includes("sec-fetch-site")

    const corpStrict = corp === "same-origin"
    const coopStrict = coop === "same-origin"
    const frameBlocked =
      frameAncestors === "'none'" ||
      frameAncestors === "'self'" ||
      xfo === "deny" ||
      xfo === "sameorigin"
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

      if (corpStrict || secFetch) blocked.push("img")
      else {
        exposed.push("img")
        findings.push({
          code: "oracle-img-exposed",
          severity: "error",
          route: route.route,
          oracle: "img",
          message: `Sensitive route "${route.route}" is exposed to cross-origin <img> load/error oracle (add CORP: same-origin or enforce Sec-Fetch-Site).`,
        })
      }

      if (corpStrict || secFetch || (nosniff && route.contentType === "json")) blocked.push("script")
      else {
        exposed.push("script")
        findings.push({
          code: "oracle-script-exposed",
          severity: "error",
          route: route.route,
          oracle: "script",
          message: `Sensitive route "${route.route}" is exposed to cross-origin <script> oracle (add CORP: same-origin, nosniff, or Sec-Fetch-Site check).`,
        })
      }

      if (frameBlocked || secFetch) blocked.push("iframe")
      else {
        exposed.push("iframe")
        findings.push({
          code: "oracle-iframe-exposed",
          severity: "error",
          route: route.route,
          oracle: "iframe",
          message: `Sensitive route "${route.route}" is exposed to cross-origin <iframe> oracle (add CSP frame-ancestors 'none'/'self' or X-Frame-Options).`,
        })
      }

      if (coopStrict) blocked.push("window.open")
      else {
        exposed.push("window.open")
        findings.push({
          code: "oracle-window-open-exposed",
          severity: "error",
          route: route.route,
          oracle: "window.open",
          message: `Sensitive route "${route.route}" is exposed to window.open opener/COOP oracle (add COOP: same-origin).`,
        })
      }

      if (corsSafe && (corpStrict || secFetch)) blocked.push("fetch-no-cors")
      else {
        exposed.push("fetch-no-cors")
        findings.push({
          code: "oracle-fetch-no-cors-exposed",
          severity: "error",
          route: route.route,
          oracle: "fetch-no-cors",
          message: `Sensitive route "${route.route}" is exposed to cross-origin fetch(no-cors) oracle (add CORP: same-origin or Sec-Fetch-Site guard).`,
        })
      }

      smtEntries.push({
        route: route.route,
        id: `r${i}_${sanitizeSmtId(route.route)}`,
        corp: corpStrict,
        coop: coopStrict,
        frameBlocked,
        secFetch,
        nosniff,
        corsSafe,
      })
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
    smt2: emitSmt2(smtEntries),
  }
}
