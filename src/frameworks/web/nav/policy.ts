import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import type { AnalysisInput } from "../../../kernel/analysis"
import { Boundary, NAVIGATION, set, term, type Decisions, type Issue, type Observation, type Site } from "./model"
import { JavaScriptThrow, ParsedURL, ProjectedInput, QueryString, URLPart, asPrimitive, type UrlOriginSymbol, type Value } from "./values"

export interface DestinationPolicy {
  readonly origins: readonly string[]
  readonly schemes: readonly string[]
}

export interface RouteOptions {
  readonly policy: DestinationPolicy | undefined
  readonly base: URL | undefined
  readonly error: string | undefined
}

const stringList = (value: unknown): readonly string[] | undefined => (Array.isArray(value) && value.every((entry) => typeof entry === "string") ? (value as string[]) : undefined)

export const readRouteOptions = (input: AnalysisInput): RouteOptions => {
  const options = input.options?.get(NAVIGATION)
  const configuredBase = options?.baseUrl
  const invalid = (error: string): RouteOptions => ({ policy: undefined, base: undefined, error })
  let base: URL | undefined
  if (configuredBase !== undefined) {
    if (typeof configuredBase !== "string") return invalid("The navigation policy baseUrl must be an absolute HTTP or HTTPS URL.")
    try {
      base = new URL(configuredBase)
      if (base.protocol !== "http:" && base.protocol !== "https:") return invalid("The navigation policy baseUrl must be an absolute HTTP or HTTPS URL.")
    } catch {
      return invalid("The navigation policy baseUrl is not a valid absolute URL.")
    }
  }
  const originInputs = stringList(options?.allowedOrigins) ?? (options?.allowedOrigins === undefined ? input.allowedOrigins : undefined)
  if (originInputs === undefined || originInputs.length === 0)
    return { base, policy: undefined, error: "Set allowedOrigins on the navigation rule to check the destination against an explicit routing policy." }
  const origins = new Set<string>()
  const defaultSchemes = new Set<string>()
  for (const inputOrigin of originInputs) {
    try {
      const normalized = new URL(inputOrigin)
      if (
        normalized.origin === "null" ||
        normalized.pathname !== "/" ||
        normalized.username !== "" ||
        normalized.password !== "" ||
        normalized.search !== "" ||
        normalized.hash !== ""
      )
        return invalid("Each allowedOrigins entry must be an origin with no credentials, path, query, or fragment.")
      origins.add(normalized.origin)
      defaultSchemes.add(normalized.protocol)
    } catch {
      return invalid("The navigation policy contains an invalid origin.")
    }
  }
  const schemeInputs = options?.allowedSchemes === undefined ? [...defaultSchemes] : stringList(options.allowedSchemes)
  if (schemeInputs === undefined || schemeInputs.length === 0) return invalid("The navigation policy allowedSchemes must contain at least one URL scheme.")
  const schemes = new Set<string>()
  for (const value of schemeInputs) {
    const scheme = (value.endsWith(":") ? value : value + ":").toLowerCase()
    if (!/^[a-z][a-z0-9+.-]*:$/.test(scheme)) return invalid("The navigation policy contains an invalid scheme name.")
    schemes.add(scheme)
  }
  return { base, policy: { origins: [...origins], schemes: [...schemes] }, error: undefined }
}

interface Constraint {
  readonly part: "origin" | "protocol"
  readonly value: string
  readonly equal: boolean
}

const absolute = (text: string): URL | undefined => {
  try {
    return new URL(text)
  } catch {
    return undefined
  }
}

const protocolFor = (origin: string): string | undefined => {
  if (origin === "null") return undefined
  const url = absolute(origin)
  return url?.origin === origin && url.protocol !== "blob:" ? url.protocol : undefined
}

const stableUrlProperties = new Set(["pathname", "search", "hash"])
const readableUrlProperties = new Set(["href", "origin", "protocol", "username", "password", "host", "hostname", "port", "pathname", "search", "hash"])

export class Navigation {
  private readonly symbols = new Map<string, UrlOriginSymbol | undefined>()
  private readonly pathFields = new Map<number, Constraint[]>()
  private readonly inputValues = new Map<string, string>()
  private readonly inputTests = new Map<string, Set<string>>()
  private next = 0

  constructor(
    readonly options: RouteOptions,
    readonly decisions: Decisions,
    readonly rows: Observation[],
    readonly issues: Issue[],
    readonly enabled: boolean
  ) {}

  text(value: Value, node: Node): string {
    if (value instanceof ParsedURL && value.url) return value.url.href
    if (value instanceof ProjectedInput) {
      const resolved = this.inputValues.get(value.id)
      if (resolved !== undefined) return resolved
    }
    return String(asPrimitive(value, node))
  }

  parse(value: Value, base: string | undefined, node: Node): ParsedURL | undefined {
    if (value instanceof QueryString) throw new Boundary("Use URLSearchParams to project the initial document query.", node)
    if (value instanceof URLPart && value.field === "href") return new ParsedURL(value.target.url, value.target.symbol)
    if (value instanceof ParsedURL) return value.url === undefined ? new ParsedURL(undefined, value.symbol) : new ParsedURL(new URL(value.url.href))
    if (value instanceof ProjectedInput && !this.inputValues.has(value.id)) {
      const key = JSON.stringify([value.id, base])
      if (!this.symbols.has(key)) {
        const valid = this.decisions.select(2, "URL parser accepts the string input") === 0
        const symbol = valid ? this.newSymbol(value, base, []) : undefined
        this.symbols.set(key, symbol)
      }
      const known = this.symbols.get(key)
      return known === undefined ? undefined : new ParsedURL(undefined, known)
    }
    const text = this.text(value, node)
    try {
      return new ParsedURL(base === undefined ? new URL(text) : new URL(text, base))
    } catch {
      return undefined
    }
  }

  private newSymbol(input: ProjectedInput, base: string | undefined, constraints: Constraint[]): UrlOriginSymbol {
    const id = ++this.next
    this.pathFields.set(id, constraints)
    return { id, input, base }
  }

  private constraintsFor(target: ParsedURL): Constraint[] {
    return this.pathFields.get(target.symbol!.id)!
  }

  read(url: ParsedURL, key: string, node: Node): Value {
    if (readableUrlProperties.has(key)) {
      if (url.url !== undefined) return url.url[key as "href"]
      if (key === "href" || key === "origin" || key === "protocol") return new URLPart(new ParsedURL(undefined, url.symbol), key)
      throw new Boundary(`The '${key}' field of an unrestricted URL is outside the declared policy projection.`, node)
    }
    throw new Boundary(`The URL field '${key}' is outside the parsed URL projection.`, node)
  }

  write(url: ParsedURL, key: string, value: Value, node: Node): void {
    if (!readableUrlProperties.has(key) || key === "origin") throw new JavaScriptThrow(undefined, "TypeError")
    if (url.url !== undefined && !(value instanceof ProjectedInput) && !(value instanceof URLPart)) {
      try {
        url.url[key as "href"] = this.text(value, node)
      } catch {
        throw new JavaScriptThrow(undefined, "TypeError")
      }
      return
    }
    if (key === "href") {
      const target = this.parse(value, undefined, node)
      if (target === undefined) throw new JavaScriptThrow(undefined, "TypeError")
      url.url = target.url
      url.symbol = target.symbol
      return
    }
    if (stableUrlProperties.has(key) && (typeof value === "string" || value instanceof ProjectedInput)) return
    if (url.symbol === undefined) throw new Boundary("A symbolic URL component assignment needs a native parser transfer.", node)
    const constraints = this.constraintsFor(url)
    const origin = constraints.find((entry) => entry.part === "origin" && entry.equal)?.value
    if (origin === undefined || origin === "null") throw new Boundary("The URL mutation needs the normalized origin before assignment.", node)
    const proxy = new URL(origin)
    if (proxy.protocol !== "https:" && proxy.protocol !== "http:") throw new Boundary("The URL mutation needs a normalized HTTP or HTTPS origin.", node)
    const next = this.text(value, node)
    if (key === "protocol" && !["https", "https:", "http", "http:"].includes(next.toLowerCase()))
      throw new Boundary("Changing between unlike URL scheme families needs a full parser transfer.", node)
    const tupleUrl = this.compare(new URLPart(new ParsedURL(undefined, url.symbol), "protocol"), proxy.protocol, node)
    if (!tupleUrl) return
    proxy[key as "href"] = next
    const original = url.symbol
    url.symbol = this.newSymbol(original.input, original.base, [
      { part: "origin", value: proxy.origin, equal: true },
      { part: "protocol", value: proxy.protocol, equal: true },
    ])
  }

  compare(left: Value, right: Value, node: Node): boolean | undefined {
    if (right instanceof ProjectedInput || right instanceof URLPart) {
      if (left instanceof ProjectedInput || left instanceof URLPart) {
        if (left instanceof ProjectedInput && right instanceof ProjectedInput && left.id === right.id) return true
        if (
          left instanceof URLPart &&
          right instanceof URLPart &&
          (left === right || (left.field !== "href" && left.target.symbol?.id === right.target.symbol?.id && left.field === right.field))
        )
          return true
        throw new Boundary("Equality between different unbounded URL fields is outside the local policy projection.", node)
      }
      return this.compare(right, left, node)
    }
    if (!(left instanceof ProjectedInput) && !(left instanceof URLPart)) return undefined
    if (typeof right !== "string") return false
    if (left instanceof QueryString) throw new Boundary("A raw query comparison needs the complete query strings.", node)
    if (left instanceof ProjectedInput) {
      const known = this.inputValues.get(left.id)
      if (known !== undefined) return known === right
      const excluded = this.inputTests.get(left.id) ?? new Set<string>()
      this.inputTests.set(left.id, excluded)
      if (excluded.has(right)) return false
      const parsedControls: { readonly symbol: UrlOriginSymbol; readonly url: URL }[] = []
      for (const [id, symbol] of this.symbols) {
        const [input, base] = JSON.parse(id) as [string, string | null]
        if (input !== left.id) continue
        let parsed: URL | undefined
        try {
          parsed = base === null ? new URL(right) : new URL(right, base)
        } catch {
          /* parser rejection is a modeled branch */
        }
        if (parsed === undefined && symbol === undefined) continue
        if (parsed === undefined || symbol === undefined) return false
        const facts = this.pathFields.get(symbol.id)!
        for (const fact of facts) if ((parsed[fact.part] === fact.value) !== fact.equal) return false
        parsedControls.push({ symbol, url: parsed })
      }
      const equal = this.decisions.select(2, "raw input equals source string") === 0
      if (equal) {
        this.inputValues.set(left.id, right)
        for (const { symbol, url } of parsedControls)
          this.pathFields.get(symbol.id)!.push({ part: "origin", value: url.origin, equal: true }, { part: "protocol", value: url.protocol, equal: true })
      } else excluded.add(right)
      return equal
    }
    if (left.field === "href") throw new Boundary("Serialized URL equality needs a path and query model.", node)
    const constraints = this.constraintsFor(left.target)
    const same = constraints.find((entry) => entry.part === left.field && (entry.equal || entry.value === right))
    if (same !== undefined) return same.equal && same.value === right
    const other = constraints.find((entry) => entry.part !== left.field && entry.equal)
    const origin = left.field === "origin" ? right : other?.value
    if (left.field === "origin" && right !== "null" && protocolFor(right) === undefined) return false
    if (left.field === "protocol" && !/^[a-z][a-z0-9+.-]*:$/.test(right)) return false
    const standard = origin === undefined ? undefined : protocolFor(origin)
    if (standard !== undefined) {
      const protocolConstraints = constraints.filter((entry) => entry.part === "protocol")
      const compatible = [standard, "blob:"].filter((protocol) => protocolConstraints.every((guard) => (guard.value === protocol) === guard.equal))
      if (left.field === "origin" && compatible.length === 0) return false
      if (left.field === "protocol" && !compatible.includes(right)) return false
      if (left.field === "protocol" && compatible.length === 1) {
        constraints.push({ part: left.field, value: right, equal: true })
        return true
      }
    }
    const tupleProtocol = (protocol: string): boolean => ["http:", "https:", "ftp:", "ws:", "wss:"].includes(protocol)
    if (origin === "null") {
      const protocol = left.field === "protocol" ? right : other?.value
      if (protocol !== undefined && tupleProtocol(protocol)) return false
    }
    const equal = this.decisions.select(2, `normalized ${left.field} equals policy literal`) === 0
    constraints.push({ part: left.field, value: right, equal })
    return equal
  }

  inputBindings(): Readonly<Record<string, string>> {
    return Object.fromEntries(this.inputValues)
  }

  observe(value: Value, mode: string, site: Site, node: Node, base: string | undefined): void {
    if (!this.enabled) return
    const { policy, error } = this.options
    if (policy === undefined) {
      this.issues.push({ rule: NAVIGATION, site, reason: error ?? "No routing policy was supplied." })
      return
    }
    if (base === undefined && value instanceof ProjectedInput && !this.inputValues.has(value.id)) {
      this.issues.push({ rule: NAVIGATION, site, reason: "An unrestricted destination can be relative. Supply baseUrl to check the relative inputs." })
    }
    const parsed = this.parse(value, base, node)
    if (parsed === undefined) {
      if (base === undefined && typeof value === "string" && absolute(value) === undefined)
        this.issues.push({ rule: NAVIGATION, site, reason: "The destination is not an absolute URL. Supply baseUrl to resolve relative destinations." })
      return
    }
    const atoms = new Map<string, number>()
    const atom = (text: string): number => {
      const id = atoms.get(text) ?? atoms.size + 1
      atoms.set(text, id)
      return id
    }
    const schemes = set(policy.schemes.map(atom))
    const origins = set(policy.origins.map(atom))
    const destination = (protocol: string | number, origin: string | number): string => term("DestinationConforms", term("Destination", protocol, origin), schemes, origins)
    const concrete = parsed.url
    let proposition: string
    let model: Record<string, unknown>
    if (concrete !== undefined) {
      proposition = destination(atom(concrete.protocol), atom(concrete.origin))
      model = { from: mode, raw: this.text(value, node), base: base ?? null, destination: concrete.href, protocol: concrete.protocol, origin: concrete.origin }
    } else {
      const constraints = this.constraintsFor(parsed)
      const originNames = new Set([...policy.origins, ...constraints.filter((entry) => entry.part === "origin").map((entry) => entry.value)])
      const compatibility = [...originNames].flatMap((origin) => {
        const standard = protocolFor(origin)
        return standard === undefined ? [] : [`(origin == ${atom(origin)} ==> (protocol == ${atom(standard)} || protocol == ${atom("blob:")}))`]
      })
      const conditions = constraints.map((entry) => `(${entry.part} ${entry.equal ? "==" : "!="} ${atom(entry.value)})`)
      proposition = `forall protocol: int, origin: int :: (${[...compatibility, ...conditions].join(" && ") || "true"}) ==> ${destination("protocol", "origin")}`
      model = {
        from: mode,
        source: parsed.symbol?.input.inputName,
        base: parsed.symbol?.base ?? null,
        guards: [...constraints],
        urlDomain: "WHATWG URL origin/protocol projection",
      }
    }
    this.rows.push({
      rule: NAVIGATION,
      site,
      obligation: "destination policy",
      proposition,
      property: "The destination conforms to the declared URL scheme and origin policy.",
      violation: "The destination falls outside the declared URL scheme or origin policy.",
      model: { ...model, policy, atoms: Object.fromEntries(atoms) },
      ...(concrete === undefined ? { symbolic: true } : {}),
    })
  }
}

export const routeSamples = (options: RouteOptions): readonly string[] => [
  ...new Set([
    ...(options.policy?.origins.slice(0, 4).map((origin) => origin + "/screenproof") ?? []),
    "https://screenproof-route.invalid/screenproof",
    "http://screenproof-route.invalid/screenproof",
    "web+screenproof:local",
    "/screenproof",
  ]),
]
