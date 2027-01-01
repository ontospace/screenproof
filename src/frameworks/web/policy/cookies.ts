import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { asPrimitive, type Value } from "../nav/values"
import { webError, COOKIE, term, textTerm, type PolicySink } from "./model"
import type { CookieContext, Exposure, Isolation } from "./options"

type SiteValue = "Default" | "Lax" | "Strict" | "NoneSite"
type Prefix = "NoPrefix" | "SecurePrefix" | "HostPrefix"

interface CookieValue {
  readonly validPair: boolean
  readonly sameSite: SiteValue
  readonly secure: boolean
  readonly httpOnly: boolean
  readonly domain: string | undefined
  readonly path: string | undefined
  readonly prefix: Prefix
  readonly partitioned: boolean
  readonly name: string
  readonly value: string
  readonly expiry: "session" | "remove" | "unknown"
}

const trimWhitespace = (text: string): string => {
  let start = 0
  let end = text.length
  while (start < end && (text[start] === " " || text[start] === "\t")) start += 1
  while (end > start && (text[end - 1] === " " || text[end - 1] === "\t")) end -= 1
  return text.slice(start, end)
}

const pair = (text: string): readonly [string, string] => {
  const equal = text.indexOf("=")
  return equal === -1 ? ["", trimWhitespace(text)] : [trimWhitespace(text.slice(0, equal)), trimWhitespace(text.slice(equal + 1))]
}

const hasControl = (text: string): boolean => [...text].some((char) => (char < " " && char !== "\t") || char === "\u007f")

const parseCookie = (text: string): CookieValue => {
  const [raw, ...attributes] = text.split(";")
  const [name, value] = pair(raw!)
  const entries = new Map<string, string>()
  for (const attr of attributes) {
    const [nameIfEqual, parsed] = pair(attr)
    const key = (nameIfEqual === "" && !attr.includes("=") ? parsed : nameIfEqual).toLowerCase()
    const value = attr.includes("=") ? parsed : ""
    if (value.length > 1024 || (key === "domain" && value === "")) continue
    entries.set(key, value)
  }
  const mode = entries.get("samesite")?.toLowerCase()
  const sameSite = mode === "none" ? "NoneSite" : mode === "lax" ? "Lax" : mode === "strict" ? "Strict" : "Default"
  const prefixedText = (name || value).toLowerCase()
  const prefix = prefixedText.startsWith("__host-") ? "HostPrefix" : prefixedText.startsWith("__secure-") ? "SecurePrefix" : "NoPrefix"
  const validPair = !hasControl(text) && name.length + value.length > 0 && name.length + value.length <= 4096 && (name !== "" || prefix === "NoPrefix")
  const age = entries.get("max-age")
  const expiry =
    age === "0" || (age !== undefined && age.length > 1 && age.startsWith("-") && [...age.slice(1)].every((char) => char >= "0" && char <= "9"))
      ? "remove"
      : entries.has("expires") || age !== undefined
        ? "unknown"
        : "session"
  return {
    validPair,
    sameSite,
    secure: entries.has("secure"),
    httpOnly: entries.has("httponly"),
    domain: entries.get("domain"),
    path: entries.get("path"),
    prefix,
    partitioned: entries.has("partitioned"),
    name,
    value,
    expiry,
  }
}

interface CookieMutation {
  readonly admitted: boolean
  readonly key: string
  readonly name: string
  readonly value: string
  readonly path: string
  readonly expiry: CookieValue["expiry"]
}

const defaultPath = (url: URL | undefined): string => {
  const path = url?.pathname ?? "/"
  const slash = path.lastIndexOf("/")
  return slash <= 0 ? "/" : path.slice(0, slash)
}

export const observeCookie = (
  sink: PolicySink,
  profile: CookieContext | undefined,
  value: Value,
  node: Node,
  source: "document.cookie" | "Set-Cookie",
  base?: URL,
  topNavigation = false
): CookieMutation | undefined => {
  if (profile === undefined) {
    sink.issue(COOKIE, node, "Declare the cookieContext profile to check cookie admission.")
    if (source === "document.cookie") throw new Boundary("The cookie setter's origin and cookie context are unavailable.", node)
    return
  }
  const text = String(asPrimitive(value, node))
  if (source === "document.cookie" && [...text].some((char) => char.charCodeAt(0) > 127))
    throw new Boundary("The document cookie contains non-ASCII bytes outside the selected encoding model.", node)
  const cookie = parseCookie(text)
  const httpApi = source === "Set-Cookie"
  const originEligible = httpApi || !profile.opaqueOrigin
  let domainMatches = cookie.domain === undefined
  let domain = ""
  if (cookie.domain !== undefined) {
    if (base === undefined) throw new Boundary("A Domain cookie needs a declared response or document URL.", node)
    const raw = cookie.domain.startsWith(".") ? cookie.domain.slice(1) : cookie.domain
    if ([...raw].some((char) => !"abcdefghijklmnopqrstuvwxyz0123456789-.".includes(char.toLowerCase())))
      throw new Boundary("A non-ASCII or invalid cookie domain needs explicit normalization evidence.", node)
    const normalized = raw.toLowerCase()
    domain = normalized
    if (base.hostname.endsWith("." + normalized)) throw new Boundary("A parent-domain cookie needs a public-suffix profile to check admission.", node)
    domainMatches = base.hostname === normalized
    // The document host might itself be a public suffix. In that case the
    // browser can ignore a matching Domain attribute and make it host-only.
    if (domainMatches && cookie.prefix === "HostPrefix") throw new Boundary("A matching Domain attribute on a __Host- cookie needs a public-suffix profile.", node)
  }
  if (cookie.path !== undefined && !cookie.path.startsWith("/") && base === undefined)
    throw new Boundary("An invalid Path attribute needs the document URL to compute its default path.", node)
  const path = cookie.path?.startsWith("/") ? cookie.path : defaultPath(base)
  const pathIsRoot = cookie.path !== undefined && path === "/"
  const flags = term(
    "Cookie",
    cookie.validPair,
    cookie.sameSite,
    cookie.secure,
    cookie.httpOnly,
    cookie.domain !== undefined,
    textTerm(domain),
    cookie.path !== undefined,
    textTerm(path),
    cookie.prefix,
    cookie.partitioned
  )
  const context = term(
    "CookieContext",
    profile.secureTransport,
    profile.sameSiteContext,
    httpApi,
    topNavigation,
    textTerm(base?.hostname ?? ""),
    profile.browserAllows,
    profile.honorsPartitioned,
    originEligible
  )
  const { value: content, ...attributes } = cookie
  sink.observe(
    COOKIE,
    node,
    source,
    term("CookiePermitted", flags, context),
    `The modeled cookie admission checks for ${source} accept these attributes in the declared context.`,
    `The modeled cookie admission checks for ${source} reject these attributes in the declared context.`,
    { source, attributes, effectivePath: path, context: profile, topNavigation, domainMatches, originEligible }
  )
  if (source === "document.cookie" && !originEligible) throw webError("SecurityError")

  // The admission relation above is certified separately. This interpretation
  // updates the explicit local cookie jar so subsequent reads follow its state.
  const admitted =
    cookie.validPair &&
    profile.browserAllows &&
    domainMatches &&
    originEligible &&
    (!cookie.secure || profile.secureTransport) &&
    (!cookie.httpOnly || httpApi) &&
    (cookie.sameSite === "NoneSite" ? cookie.secure : profile.sameSiteContext || (httpApi && topNavigation)) &&
    (!cookie.partitioned || !profile.honorsPartitioned || cookie.secure) &&
    (cookie.prefix === "NoPrefix" || (cookie.secure && (cookie.prefix !== "HostPrefix" || (cookie.domain === undefined && pathIsRoot))))
  const key = JSON.stringify([base?.hostname, path, cookie.name, cookie.domain !== undefined, cookie.partitioned && profile.honorsPartitioned])
  return { admitted, key, name: cookie.name, value: content, path, expiry: cookie.expiry }
}

export class CookieJar {
  private readonly store = new Map<string, CookieMutation>()
  private complete: boolean

  constructor(
    private readonly profile: CookieContext | undefined,
    private readonly url: URL | undefined
  ) {
    this.complete = profile?.emptyJar === true
  }

  write(cookie: CookieMutation | undefined): void {
    if (cookie === undefined || !cookie.admitted || !this.complete) return
    if (cookie.expiry === "unknown") this.complete = false
    else if (cookie.expiry === "remove") this.store.delete(cookie.key)
    else this.store.set(cookie.key, cookie)
  }

  read(node: Node): string {
    if (!this.complete || this.url === undefined) throw new Boundary("Reading cookies requires an explicit initial jar, URL, and modeled expiration state.", node)
    if (this.profile?.opaqueOrigin) throw webError("SecurityError")
    if (!this.profile?.browserAllows) return ""
    const current = this.url.pathname
    return [...this.store.values()]
      .filter(({ path }) => current === path || (current.startsWith(path) && (path.endsWith("/") || current[path.length] === "/")))
      .sort((one, other) => other.path.length - one.path.length)
      .map(({ name, value }) => (name === "" ? value : `${name}=${value}`))
      .join("; ")
  }
}

export const isolated = (profile: Isolation): boolean =>
  "isolated" in profile
    ? profile.isolated
    : profile.secure &&
      profile.openerPolicy === "same-origin" &&
      (profile.embedderPolicy === "require-corp" || profile.embedderPolicy === "credentialless") &&
      profile.permissionGranted &&
      profile.loadedWithPolicy

export const memoryExposed = (exposure: Exposure, context: Isolation | undefined): boolean | undefined =>
  exposure === "always" ? true : exposure === "unavailable" ? false : context === undefined ? undefined : isolated(context)

const isolationTerm = (context: Isolation | undefined): string =>
  context === undefined || "isolated" in context
    ? term("KnownCapability", context?.isolated ?? false)
    : term("DocumentPolicy", context.secure, textTerm(context.openerPolicy), textTerm(context.embedderPolicy), context.permissionGranted, context.loadedWithPolicy)

export const observeMemory = (sink: PolicySink, exposure: Exposure | undefined, context: Isolation | undefined, node: Node): boolean => {
  const available = exposure === undefined ? undefined : memoryExposed(exposure, context)
  if (exposure === undefined || available === undefined) {
    sink.issue(COOKIE, node, "Declare the SharedArrayBuffer exposure and effective isolation capability for this browser.")
    throw new Boundary("Shared-memory exposure is unavailable without the selected browser profile.", node)
  }
  const profile = exposure === "always" ? "ExplicitlyExposed" : exposure === "unavailable" ? "Unavailable" : "RequiresIsolation"
  sink.observe(
    COOKIE,
    node,
    "SharedArrayBuffer exposure",
    term("SharedMemoryExposed", profile, isolationTerm(context)),
    "The browser profile exposes the SharedArrayBuffer constructor in this realm.",
    "The browser profile hides or omits the SharedArrayBuffer constructor in this realm.",
    { exposure, isolation: context ?? null }
  )
  return available
}
