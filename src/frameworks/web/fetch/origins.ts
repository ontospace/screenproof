import { runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { ParamsValue } from "../nav/primitives"
import { ParsedURL, RecordValue, URLPart, type Value } from "../nav/values"
import { ORIGIN, term, units, type Member } from "./model"
import type { FetchHost } from "./host"

export interface OriginInfo {
  readonly id: number
  readonly serialized: string
  readonly href: string
  readonly opaque: boolean
}

export const originTerm = (origin: OriginInfo): string => (origin.opaque ? term("OpaqueOrigin", origin.id) : term("TupleOrigin", units(origin.serialized)))

export class OriginPart extends URLPart {
  constructor(
    target: ParsedURL,
    readonly origin: OriginInfo
  ) {
    super(target, "origin")
  }
}

class LocationValue extends RecordValue {
  constructor(readonly url: ParsedURL) {
    super("Location")
  }
}

export class Origins {
  readonly parsed = new Map<ParsedURL, OriginInfo>()
  readonly objectURLs = new Map<string, OriginInfo>()
  readonly document: OriginInfo
  readonly location: LocationValue
  constructor(
    readonly host: FetchHost,
    readonly base: URL,
    readonly sandboxed: boolean
  ) {
    const uri = new ParsedURL(base)
    const baseOrigin = this.info(uri)
    this.document = sandboxed ? { ...baseOrigin, serialized: "null", opaque: true } : baseOrigin
    this.location = new LocationValue(uri)
  }

  info(target: ParsedURL): OriginInfo {
    const prior = this.parsed.get(target)
    if (prior !== undefined) return prior
    const url = target.url!
    const bound = this.objectURLs.get(url.href.split("#")[0]!)
    const opaque = url.origin === "null"
    const value = bound ?? { id: this.host.id(), serialized: url.origin, href: url.href, opaque }
    this.parsed.set(target, value)
    return value
  }

  url(input: Value, base: Value, site: Node): ParsedURL {
    const { host } = this
    const source = input instanceof ParsedURL && input.url !== undefined ? input.url.href : host.string(input, site)
    const prefix = base instanceof ParsedURL && base.url !== undefined ? base.url.href : base === undefined ? undefined : host.string(base, site)
    try {
      return new ParsedURL(new globalThis.URL(source, prefix))
    } catch (error) {
      if (error instanceof TypeError) throw runtimeThrow("TypeError")
      throw error
    }
  }

  read(receiver: Value, key: string, site: Node): Member {
    const { host } = this
    const target = receiver instanceof LocationValue ? receiver.url : receiver
    if (target instanceof ParsedURL) {
      const url = target.url
      if (url === undefined) throw new Boundary("An unresolved URL cannot establish an origin tuple.", site)
      if (key === "origin") {
        const info = this.info(target)
        const bound = this.objectURLs.has(url.href.split("#")[0]!)
        // A URL-origin computation produces a fresh opaque origin unless a
        // blob URL entry binds the URL to an existing environment.
        const fresh = info.opaque && !bound ? { ...info, id: this.host.id() } : info
        return { value: new OriginPart(target, fresh) }
      }
      if (key === "href" || key === "pathname" || key === "search" || key === "hash" || key === "hostname" || key === "port" || key === "protocol" || key === "host")
        return { value: url[key] }
      if (key === "searchParams") return { value: new ParamsValue(new globalThis.URLSearchParams(url.search)) }
      if (key === "toString" || key === "toJSON") return { value: host.method(receiver, key, async () => url.href) }
    }
    if (receiver instanceof OriginPart) {
      if (key === "length") return { value: receiver.origin.serialized.length }
      if (key === "toString" || key === "valueOf") return { value: host.method(receiver, key, async () => receiver) }
      if (key === "startsWith") return { value: host.method(receiver, key, async ([prefix], node) => receiver.origin.serialized.startsWith(host.string(prefix, node))) }
    }
    return undefined
  }

  compare(left: Value, right: Value, site: Node): boolean | undefined {
    const a = left instanceof OriginPart ? left.origin : undefined
    const b = right instanceof OriginPart ? right.origin : undefined
    if (a === undefined && b === undefined) return undefined
    const l = a === undefined ? left : a.serialized
    const r = b === undefined ? right : b.serialized
    // Equality to the literal "null" is a guard on the serialization.
    // Identity preservation is an obligation when comparing two origins.
    if (a !== undefined && b !== undefined) {
      this.host.emit({
        rule: ORIGIN,
        node: site,
        property: "Equality of the two serialized origins agrees with their origin identities.",
        proposition: term("OriginComparisonFaithful", originTerm(a), originTerm(b)),
        violation: "These distinct opaque origins both serialize as the string null. Their serialized equality does not establish the same origin.",
        evidence: { left: a, right: b },
        replay: async () => {
          const first = a.opaque && a.href === this.document.href && this.sandboxed ? this.document.serialized : new globalThis.URL(a.href).origin
          const second = b.opaque && b.href === this.document.href && this.sandboxed ? this.document.serialized : new globalThis.URL(b.href).origin
          if (!(first === "null" && first === second && a.opaque && b.opaque && a.id !== b.id)) return undefined
          return { leftURL: a.href, rightURL: b.href, leftOrigin: first, rightOrigin: second, distinctOriginIdentities: [a.id, b.id] }
        },
      })
    }
    return l === r
  }
}
