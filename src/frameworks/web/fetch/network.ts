import { errorObject, runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { BrowserPromise, JavaScriptThrow, ParsedURL, type Value } from "../nav/values"
import { CORS, type Member } from "./model"
import { corsProjection, preflightProjection, redirectProjection, sameOrigin, type Credentials } from "./cors"
import { createHeaders, HeaderValue, simpleHeader } from "./headers"
import { BodyValue, ByteValue, type Filter } from "./streams"
import type { OriginInfo } from "./origins"
import { SignalValue } from "./abort"
import type { FetchHost } from "./host"
import type { ResponseInput } from "./configuration"

type Mode = "cors" | "no-cors" | "same-origin"
type RedirectMode = "follow" | "error" | "manual"

class RequestValue extends BodyValue {
  constructor(
    id: number,
    stream: BodyValue["stream"],
    readonly destination: ParsedURL,
    readonly requestHeaders: HeaderValue,
    readonly method: string,
    readonly mode: Mode,
    readonly credentials: Credentials,
    readonly redirect: RedirectMode,
    signal: SignalValue
  ) {
    super(id, "Request", stream, 0, "Basic", destination.url!.href, requestHeaders, false, signal)
  }
}

const normalizedMethods = new Set(["DELETE", "GET", "HEAD", "OPTIONS", "POST", "PUT"])
const forbiddenMethods = new Set(["CONNECT", "TRACE", "TRACK"])
const methodCharacters = "!#$%&'*+-.^_`|~0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
const simple = new Set(["GET", "HEAD", "POST"])
const redirects = new Set([301, 302, 303, 307, 308])
const noBody = new Set([204, 205, 304])
const exposed = new Set(["cache-control", "content-language", "content-length", "content-type", "expires", "last-modified", "pragma"])

const reqError = (): JavaScriptThrow => runtimeThrow("TypeError")

const enumeration = <T extends string>(input: Value, values: readonly T[], fallback: T): T => {
  if (input === undefined) return fallback
  const match = values.find((entry) => entry === input)
  if (match === undefined) throw reqError()
  return match
}

const routeKey = (url: URL): string => {
  const key = new globalThis.URL(url.href)
  key.hash = ""
  return key.href
}

export class Network {
  readonly attempts = new Map<string, number>()
  readonly uncertain = new Set<BodyValue>()
  constructor(readonly host: FetchHost) {}

  async request(input: Value, init: Value, site: Node): Promise<RequestValue> {
    const { host } = this
    const prior = input instanceof RequestValue ? input : undefined
    const url = prior?.destination ?? host.origins.url(input, host.config.base.href, site)
    if (url.url!.username || url.url!.password) throw reqError()
    const field = async (key: string): Promise<Value> => await host.field(init, key, site)
    const mode = enumeration(await field("mode"), ["cors", "no-cors", "same-origin"], prior?.mode ?? "cors")
    const credentials = enumeration(await field("credentials"), ["omit", "same-origin", "include"], prior?.credentials ?? "same-origin")
    const redirect = enumeration(await field("redirect"), ["follow", "error", "manual"], prior?.redirect ?? "follow")
    const requested = host.string((await field("method")) ?? prior?.method ?? "GET", site)
    const uppercase = requested.toUpperCase()
    if (requested.length === 0 || [...requested].some((ch) => !methodCharacters.includes(ch)) || forbiddenMethods.has(uppercase)) throw reqError()
    const rawMethod = normalizedMethods.has(uppercase) ? uppercase : requested
    if (mode === "no-cors" && !simple.has(rawMethod)) throw reqError()
    const header = createHeaders(host, (await field("headers")) ?? prior?.requestHeaders, site, mode === "no-cors" ? "request-no-cors" : "request")
    const inputBody = await field("body")
    if (inputBody != null && (rawMethod === "GET" || rawMethod === "HEAD")) throw reqError()
    let stream = await host.streams.makeBody(inputBody, site)
    if (stream === null && prior?.stream != null) {
      if (prior.stream.touched || prior.stream.reader !== undefined) throw reqError()
      if (!prior.stream.predetermined) throw new Boundary("Transferring a live Request body requires stream proxy semantics.", site)
      prior.stream.reader = "internal"
      prior.stream.actions.push({ op: "Transfer", stream: prior.stream.id })
      prior.stream.touched = true
      stream = await host.streams.makeClosed(prior.stream.chunks)
    }
    const source = (await field("signal")) ?? prior?.signal
    if (source !== undefined && !(source instanceof SignalValue)) throw reqError()
    const signal = source === undefined ? host.abort.signal() : await host.abort.dependent([source], site)
    const request = new RequestValue(host.id(), stream, url, header, rawMethod, mode, credentials, redirect, signal)
    if (source !== undefined) this.signalSource.set(request, prior !== undefined && (await field("signal")) === undefined ? (this.signalSource.get(prior) ?? source) : source)
    return request
  }

  private readonly signalSource = new WeakMap<RequestValue, SignalValue>()

  async response(input: Value, init: Value, site: Node, json = false): Promise<BodyValue> {
    const { host } = this
    const status = (await host.field(init, "status", site)) ?? 200
    if (typeof status !== "number" || !Number.isInteger(status) || status < 200 || status > 599) throw runtimeThrow("RangeError")
    const headers = createHeaders(host, await host.field(init, "headers", site), site, "response")
    let body = input
    if (json) {
      const source = host.toJSON(input, site)
      body = JSON.stringify(source)
      if (body === undefined) throw reqError()
      if (!headers.values.has("content-type")) headers.values.set("content-type", "application/json")
    } else if (typeof body === "string" && !headers.values.has("content-type")) headers.values.set("content-type", "text/plain;charset=UTF-8")
    const stream = await host.streams.makeBody(body, site)
    if (stream !== null && noBody.has(status)) throw reqError()
    if (stream?.touched || stream?.reader !== undefined) throw reqError()
    const statusText = host.string((await host.field(init, "statusText", site)) ?? "", site)
    if ([...statusText].some((ch) => ch.charCodeAt(0) > 255 || (ch.charCodeAt(0) < 32 && ch !== "\t") || ch.charCodeAt(0) === 127)) throw reqError()
    return new BodyValue(host.id(), "Response", stream, status, "Default", "", headers, false, undefined, statusText)
  }

  async clone(body: BodyValue, stream: BodyValue["stream"], site: Node): Promise<BodyValue> {
    const { host } = this
    const fields = body.headers instanceof HeaderValue ? new HeaderValue(new globalThis.Headers(body.headers.values), body.headers.guard) : body.headers
    if (body instanceof RequestValue) {
      const copy = new RequestValue(
        host.id(),
        stream,
        body.destination,
        fields as HeaderValue,
        body.method,
        body.mode,
        body.credentials,
        body.redirect,
        await host.abort.dependent([body.signal!], site)
      )
      const signal = this.signalSource.get(body)
      if (signal !== undefined) this.signalSource.set(copy, signal)
      return copy
    }
    const cloned = new BodyValue(host.id(), body.role, stream, body.status, body.filter, body.url, fields, body.redirected, body.signal, body.statusText)
    if (this.uncertain.has(body)) this.uncertain.add(cloned)
    return cloned
  }

  errorResponse(): BodyValue {
    const headers = new HeaderValue(new globalThis.Headers(), "immutable")
    return new BodyValue(this.host.id(), "Response", null, 0, "ErrorResponse", "", headers, false)
  }

  redirectResponse(input: Value, status: Value, site: Node): BodyValue {
    const { host } = this
    const target = host.origins.url(input, host.config.base.href, site)
    const code = status === undefined ? 302 : host.number(status, site)
    if (!redirects.has(code)) throw runtimeThrow("RangeError")
    const headers = new HeaderValue(new globalThis.Headers({ location: target.url!.href }), "immutable")
    return new BodyValue(host.id(), "Response", null, code, "Default", "", headers, false)
  }

  read(receiver: Value, key: string): Member {
    if (!(receiver instanceof RequestValue)) return undefined
    if (key === "method") return { value: receiver.method }
    if (key === "mode") return { value: receiver.mode }
    if (key === "credentials") return { value: receiver.credentials }
    if (key === "redirect") return { value: receiver.redirect }
    return undefined
  }

  async fetch(input: Value, options: Value, site: Node): Promise<BrowserPromise> {
    const { host } = this
    const result = new BrowserPromise()
    let request: RequestValue
    try {
      request = await this.request(input, options, site)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      host.schedule.settle(result, error.value, true)
      return result
    }
    const observedSignal = this.signalSource.get(request)
    if (observedSignal !== undefined) host.abort.attempt(observedSignal, request.method + " " + routeKey(request.destination.url!), site)
    const signal = request.signal!
    let response: BodyValue | undefined
    const abort = (): void => {
      host.schedule.settle(result, signal.reason, true)
      if (response?.stream != null) host.streams.fail(response.stream, signal.reason)
    }
    if (signal.stamp !== undefined) abort()
    else {
      if (request.stream !== null) throw new Boundary("Uploading a Request body is outside the bounded Fetch network path.", site)
      signal.algorithms.add(abort)
      this.exchange(request, request.destination.url!, new globalThis.Headers(request.requestHeaders.values), request.method, "Basic", [], site, (value) => {
        if (signal.stamp !== undefined) return
        if (value === undefined) host.schedule.settle(result, errorObject("TypeError"), true)
        else {
          response = value
          host.schedule.settle(result, value)
        }
      })
    }
    return result
  }

  private exchange(
    request: RequestValue,
    url: URL,
    headers: Headers,
    method: string,
    initialFilter: Filter,
    past: readonly OriginInfo[],
    site: Node,
    settle: (response: BodyValue | undefined) => void
  ): void {
    const { host } = this
    if (past.length > 20) {
      settle(undefined)
      return
    }
    const requester = host.origins.document
    const recipient = host.origins.info(new ParsedURL(url))
    const cross = !sameOrigin(requester, recipient)
    const data = url.protocol === "data:"
    if ((url.protocol !== "http:" && url.protocol !== "https:" && !data) || (cross && !data && request.mode === "same-origin")) {
      settle(undefined)
      return
    }
    const filter = !cross || data ? initialFilter : request.mode === "no-cors" ? "Opaque" : "Cors"
    const key = routeKey(url)
    const served = data ? undefined : host.config.routes.get(key)
    const count = this.attempts.get(key) ?? 0
    if (!data) this.attempts.set(key, count + 1)
    const route = data ? this.data(url, site) : (served?.[Math.min(count, served.length - 1)] ?? this.unspecified())
    const existing = [...past, recipient]
    const serializedRequester = existing.some((origin, index) => index > 0 && !sameOrigin(existing[index - 1]!, origin) && !sameOrigin(existing[index - 1]!, requester))
      ? { ...requester, serialized: "null", opaque: true }
      : requester

    const exchangeResponse = (): void => {
      host.schedule.task("fetch", route.delayMs, `Fetch response ${key}`, async () => {
        if (request.signal!.stamp !== undefined) return
        if (route.networkError) {
          settle(undefined)
          return
        }
        if (filter === "Cors" && served !== undefined) {
          if (
            !corsProjection(
              host,
              {
                requester: serializedRequester,
                recipient,
                credentials: request.credentials,
                acao: route.headers["access-control-allow-origin"] ?? null,
                acac: route.headers["access-control-allow-credentials"] ?? null,
                route: key,
                job: "response",
              },
              site
            )
          ) {
            settle(undefined)
            return
          }
        } else if (filter === "Cors" && served === undefined && request.credentials === "include") {
          host.issue(CORS, site, "The cross-origin request includes credentials but its response headers are unavailable. Supply the response route to verify sharing.")
        }
        const move = route.headers.location
        if (move !== undefined && redirects.has(route.status)) {
          if (past.length === 20) {
            settle(undefined)
            return
          }
          if (request.redirect === "error") {
            settle(undefined)
            return
          }
          if (request.redirect === "manual") {
            settle(await this.filtered(request, "OpaqueRedirect", url, route, past.length, method))
            return
          }
          let target: URL
          try {
            target = new globalThis.URL(move, url)
          } catch (error) {
            if (!(error instanceof TypeError)) throw error
            settle(undefined)
            return
          }
          if ((target.protocol !== "http:" && target.protocol !== "https:") || target.username || target.password) {
            settle(undefined)
            return
          }
          const targetOrigin = host.origins.info(new ParsedURL(target))
          const before = headers.has("authorization")
          const redirectCrosses = !sameOrigin(recipient, targetOrigin)
          if (redirectCrosses) headers.delete("authorization")
          const after = headers.has("authorization")
          redirectProjection(
            host,
            { from: recipient, to: targetOrigin, before, after, sourceCookieRetained: headers.has("cookie") && redirectCrosses, route: key, destination: routeKey(target) },
            site
          )
          const destinationMethod = (route.status === 303 && method !== "GET" && method !== "HEAD") || ([301, 302].includes(route.status) && method === "POST") ? "GET" : method
          if (destinationMethod !== method) for (const name of ["content-encoding", "content-language", "content-location", "content-type"]) headers.delete(name)
          this.exchange(request, target, headers, destinationMethod, filter, existing, site, settle)
          return
        }
        const response = await this.filtered(request, filter, url, route, past.length, method)
        if (!data && served === undefined && filter !== "Opaque") this.uncertain.add(response)
        settle(response)
      })
    }
    const unsafe = [...headers].flatMap(([name, value]) => (simpleHeader(name, value) ? [] : [name]))
    if (filter !== "Cors" || (simple.has(method) && unsafe.length === 0) || served === undefined) {
      exchangeResponse()
      return
    }
    const preflight = route.preflight
    if (preflight === undefined) throw new Boundary("This cross-origin exchange needs an associated cold CORS preflight response.", site)
    host.schedule.task("fetch", preflight.delayMs, `Fetch preflight ${key}`, async () => {
      if (request.signal!.stamp !== undefined) return
      const safe = preflightProjection(
        host,
        {
          requester: serializedRequester,
          recipient,
          credentials: request.credentials,
          acao: preflight.headers["access-control-allow-origin"] ?? null,
          acac: preflight.headers["access-control-allow-credentials"] ?? null,
          allowHeaders: preflight.headers["access-control-allow-headers"] ?? null,
          methods: preflight.headers["access-control-allow-methods"] ?? null,
          unsafeHeaders: unsafe,
          method,
          route: key,
          job: "preflight",
          status: preflight.status,
        },
        site
      )
      if (safe) exchangeResponse()
      else settle(undefined)
    })
  }

  private async filtered(request: RequestValue, filter: Filter, url: URL, route: ResponseInput, redirected: number, method: string): Promise<BodyValue> {
    const { host } = this
    const hidden = filter === "Opaque" || filter === "OpaqueRedirect"
    const native = new globalThis.Headers()
    if (!hidden) {
      const expose = new Set(route.headers["access-control-expose-headers"]?.split(",").map((value) => value.trim().toLowerCase()))
      const wildcard = request.credentials !== "include" && expose.has("*")
      for (const [name, value] of Object.entries(route.headers)) {
        if (name === "set-cookie" || name === "set-cookie2") continue
        if (filter === "Basic" || wildcard || exposed.has(name) || expose.has(name)) native.set(name, value)
      }
    }
    const stream = hidden || method === "HEAD" || noBody.has(route.status) ? null : await host.streams.makeClosed((route.chunks ?? []).map((bytes) => new ByteValue(bytes)))
    return new BodyValue(
      host.id(),
      "Response",
      stream,
      hidden ? 0 : route.status,
      filter,
      hidden && filter !== "OpaqueRedirect" ? "" : routeKey(url),
      new HeaderValue(native, "immutable"),
      !hidden && redirected > 0,
      this.signalSource.get(request)
    )
  }

  private unspecified(): ResponseInput {
    // Separate finite cases for network failure, successful content, non-OK
    // JSON, empty status, and malformed JSON. Route-dependent verdicts need
    // declared input. Structural receiver/ownership rules use these lanes.
    const choice = this.host.decisions.select(5, "undeclared network outcome")
    const ok = choice === 0 || choice === 1
    const body = choice === 0 || choice === 2 ? '{"sample":"€"}' : "non-JSON sample"
    const bytes = new globalThis.TextEncoder().encode(body)
    const split = bytes.indexOf(226) + 1
    return {
      status: choice === 3 ? 204 : ok ? 200 : 400,
      headers: { "content-type": "application/json" },
      chunks: choice === 3 ? null : split > 0 ? [bytes.slice(0, split), bytes.slice(split)] : [bytes],
      delayMs: 0,
      networkError: choice === 4,
    }
  }

  private data(url: URL, site: Node): ResponseInput {
    const path = url.href.slice("data:".length).split("#")[0]!
    const comma = path.indexOf(",")
    if (comma < 0) return { status: 200, headers: {}, chunks: null, delayMs: 0, networkError: true }
    const mime = path.slice(0, comma).trim()
    const encoded = path.slice(comma + 1)
    const bytes: number[] = []
    for (let i = 0; i < encoded.length; i += 1) {
      const esc = encoded.slice(i + 1, i + 3)
      if (encoded[i] === "%" && esc.length === 2 && [...esc].every((c) => "0123456789abcdefABCDEF".includes(c))) {
        bytes.push(Number.parseInt(esc, 16))
        i += 2
      } else bytes.push(encoded.charCodeAt(i))
    }
    let body = new Uint8Array(bytes)
    const base64 = mime.toLowerCase().endsWith(";base64")
    if (base64) {
      try {
        body = Uint8Array.from(globalThis.atob(new globalThis.TextDecoder().decode(body)), (c) => c.charCodeAt(0))
      } catch (error) {
        if (!(error instanceof globalThis.DOMException)) throw new Boundary("The data URL base64 decoder could not be projected.", site)
        return { status: 200, headers: {}, chunks: null, delayMs: 0, networkError: true }
      }
    }
    return { status: 200, headers: { "content-type": (base64 ? mime.slice(0, -7) : mime) || "text/plain;charset=US-ASCII" }, chunks: [body], delayMs: 0, networkError: false }
  }

  statusInput(body: BodyValue, key: string, node: Node): void {
    if (!this.uncertain.has(body)) return
    if (key === "status") throw new Boundary("The exact HTTP status of this response is unavailable. Supply a finite response route for status-dependent control.", node)
  }
}
