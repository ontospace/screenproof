import type { Node } from "../../../lang/ts"
import { CORS, seq, term, units } from "./model"
import { originTerm, type OriginInfo } from "./origins"
import type { FetchHost } from "./host"

export type Credentials = "include" | "same-origin" | "omit"
export const credentialTerm = (mode: Credentials): string => (mode === "include" ? "Include" : mode === "same-origin" ? "SameOrigin" : "Omit")

export const sameOrigin = (left: OriginInfo, right: OriginInfo): boolean =>
  left.opaque || right.opaque ? left.opaque && right.opaque && left.id === right.id : left.serialized === right.serialized

interface CorsProjection {
  readonly requester: OriginInfo
  readonly recipient: OriginInfo
  readonly credentials: Credentials
  readonly acao: string | null
  readonly acac: string | null
  readonly route: string
  readonly job: "preflight" | "response"
}

export const corsProjection = (host: FetchHost, facts: CorsProjection, site: Node): boolean => {
  const { requester, credentials, acao, acac } = facts
  const allowed = acao === null ? "NoOrigin" : acao === "*" ? "Wildcard" : term("ExactOrigin", units(acao))
  host.emit({
    rule: CORS,
    node: site,
    property: "The associated cross-origin response satisfies the Fetch sharing rule for this request credentials mode.",
    proposition: term("CredentialsMatch", term("CorsCheck", credentialTerm(credentials), originTerm(requester), allowed, acac === "true")),
    violation: "The configured cross-origin response fails the Fetch CORS sharing check for this request origin and credentials mode.",
    evidence: { ...facts, credentialAccess: acac === "true" },
    replay: async () => {
      const headers = new globalThis.Headers()
      if (acao !== null) headers.set("access-control-allow-origin", acao)
      if (acac !== null) headers.set("access-control-allow-credentials", acac)
      // Per the Fetch CORS table, an included credential mode requires both
      // an exact serialized request origin and literal lowercase true.
      const allowedOrigin = headers.get("access-control-allow-origin")
      const allowedCredentials = headers.get("access-control-allow-credentials")
      const expected = credentials !== "include" ? [requester.serialized, "*"] : [requester.serialized]
      const rejected = allowedOrigin === null || !expected.includes(allowedOrigin) || (credentials === "include" && allowedCredentials !== "true")
      return rejected ? { origin: requester.serialized, mode: credentials, acao: allowedOrigin, acac: allowedCredentials, outcome: "network error", route: facts.route } : undefined
    },
  })
  return (acao === "*" && credentials !== "include") || (acao === requester.serialized && (credentials !== "include" || acac === "true"))
}

interface PreflightProjection extends CorsProjection {
  readonly status: number
  readonly method: string
  readonly methods: string | null
  readonly unsafeHeaders: readonly string[]
  readonly allowHeaders: string | null
}

const tokenChars = "!#$%&'*+-.^_`|~0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
const tokens = (header: string | null, lowercase = false): string[] | undefined => {
  if (header === null) return []
  const items = header
    .split(",")
    .map((token) => token.trim())
    .filter((token) => token !== "")
  if (items.some((token) => [...token].some((ch) => !tokenChars.includes(ch)))) return undefined
  return lowercase ? items.map((token) => token.toLowerCase()) : items
}

export const preflightProjection = (host: FetchHost, facts: PreflightProjection, site: Node): boolean => {
  const sharing = corsProjection(host, facts, site)
  if (!sharing) return false
  const methods = tokens(facts.methods)
  const allowed = tokens(facts.allowHeaders, true)
  const permit = (header: string, target: readonly string[]) => target.includes(header) || (header !== "authorization" && facts.credentials !== "include" && target.includes("*"))
  const localAdmits = (): boolean =>
    methods !== undefined &&
    allowed !== undefined &&
    200 <= facts.status &&
    facts.status <= 299 &&
    (["GET", "HEAD", "POST"].includes(facts.method) || methods.includes(facts.method) || (facts.credentials !== "include" && methods.includes("*"))) &&
    facts.unsafeHeaders.every((header) => permit(header, allowed))
  host.emit({
    rule: CORS,
    node: site,
    property: "The cold CORS preflight permits the actual method and every unsafe request header.",
    proposition: term(
      "PreflightAdmits",
      facts.status,
      credentialTerm(facts.credentials),
      units(facts.method),
      methods !== undefined && allowed !== undefined,
      seq((methods ?? []).map(units)),
      seq(facts.unsafeHeaders.map(units)),
      seq((allowed ?? []).map(units))
    ),
    violation: "This CORS preflight does not authorize the reached request method or header set.",
    evidence: { ...facts },
    replay: async () =>
      !localAdmits()
        ? {
            method: facts.method,
            unsafeHeaders: facts.unsafeHeaders,
            allowedMethods: methods ?? null,
            allowedHeaders: allowed ?? null,
            credentials: facts.credentials,
            status: facts.status,
            outcome: "preflight rejection",
          }
        : undefined,
  })
  return localAdmits()
}

interface RedirectProjection {
  readonly from: OriginInfo
  readonly to: OriginInfo
  readonly before: boolean
  readonly after: boolean
  readonly sourceCookieRetained: boolean
  readonly route: string
  readonly destination: string
}
export const redirectProjection = (host: FetchHost, facts: RedirectProjection, site: Node): void => {
  host.emit({
    rule: CORS,
    node: site,
    property: "The browser redirect applies cross-origin Authorization stripping and destination cookie selection.",
    proposition: term("RedirectFollowsCredentialRules", term("RedirectHop", originTerm(facts.from), originTerm(facts.to), facts.before, facts.after, facts.sourceCookieRetained)),
    violation: "The modeled redirect retains credentials from the source request outside their origin.",
    evidence: { ...facts },
    // The browser's automatic redirect is deterministic with respect to
    // stripping. A hypothetical non-conforming browser is not a witness.
    replay: async () => undefined,
  })
}
