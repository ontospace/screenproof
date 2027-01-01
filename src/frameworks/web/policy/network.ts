import { webError } from "./model"
import { URL } from "node:url"
import { Buffer } from "node:buffer"
import type { Node } from "../../../lang/ts"
import { Boundary, type Decisions } from "../nav/model"
import type { Scheduler } from "../nav/schedule"
import { EventTargetValue, EventValue } from "../nav/events"
import { BrowserPromise, Native, ParsedURL, RecordValue, asPrimitive, type Value } from "../nav/values"
import type { Lifecycle } from "./lifecycle"
import type { PolicyOptions } from "./options"

const headerCharacters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!#$%&'*+-.^_`|~"

const headerParts = (name: Value, value: Value, node: Node): readonly [string, string] => {
  const key = String(asPrimitive(name, node)).toLowerCase()
  const text = String(asPrimitive(value, node)).trim()
  if (key === "" || [...key].some((char) => !headerCharacters.includes(char)) || [...text].some((char) => char === "\n" || char === "\r" || char === "\0"))
    throw webError("TypeError")
  if ([...(key + text)].some((char) => char.codePointAt(0)! > 255)) throw webError("TypeError")
  return [key, text]
}

export class HeadersValue extends RecordValue {
  readonly entries = new Map<string, string[]>()

  constructor(input: Value, node: Node) {
    super("Headers")
    if (input === undefined) return
    if (input instanceof HeadersValue) {
      for (const [key, values] of input.entries) this.entries.set(key, [...values])
    } else if (Array.isArray(input)) {
      for (const item of input) {
        if (!Array.isArray(item) || item.length !== 2) throw webError("TypeError")
        this.set(item[0], item[1], node, true)
      }
    } else if (input instanceof RecordValue && input.type === "Object") {
      for (const [key, value] of input.fields) this.set(key, value, node, true)
    } else throw new Boundary("Headers initialization needs a modeled Web IDL iterable or record.", node)
  }

  set(name: Value, value: Value, node: Node, append: boolean): void {
    const [key, text] = headerParts(name, value, node)
    const earlier = append ? (this.entries.get(key) ?? []) : []
    this.entries.set(key, [...earlier, text])
  }
}

export class ResponseValue extends RecordValue {
  constructor(
    readonly status: number,
    readonly headers: HeadersValue,
    readonly body: string | undefined,
    readonly url: string
  ) {
    super("Response")
  }
}

class RequestValue extends RecordValue {
  constructor(
    readonly url: string,
    readonly init: Value
  ) {
    super("Request")
  }
}

export class SocketValue extends EventTargetValue {
  state = 0
  constructor(
    readonly url: string,
    readonly connection: number
  ) {
    super("WebSocket")
  }
}

const initializer = (input: Value, node: Node): ReadonlyMap<string, Value> => {
  if (input === undefined || input === null) return new Map()
  if (!(input instanceof RecordValue) || input.type !== "Object") throw new Boundary("The network options need a modeled dictionary.", node)
  return input.fields
}

export const resolvedUrl = (input: Value, base: URL | undefined, node: Node): URL => {
  if (input instanceof ParsedURL && input.url !== undefined) return new URL(input.url.href)
  try {
    return new URL(String(asPrimitive(input, node)), base)
  } catch (error) {
    if (error instanceof Boundary) throw error
    if (base === undefined) throw new Boundary("A relative or unresolved URL needs an explicit baseUrl.", node)
    throw webError("TypeError")
  }
}

export class Network {
  private readonly sockets = new Map<number, SocketValue>()
  constructor(
    private readonly queue: Scheduler,
    private readonly decisions: Decisions,
    private readonly options: PolicyOptions,
    private readonly lifecycle: Lifecycle,
    private readonly event: (target: EventTargetValue, event: EventValue, node: Node) => Promise<unknown>
  ) {}

  private latency(node: Node): number {
    const choices = this.options.activation.networkDelayMs
    if (choices === undefined) throw new Boundary("Declare networkDelayMs to model the local response schedule.", node)
    return choices[this.decisions.select(choices.length, "declared response delay")]!
  }

  fetch([urlArg, initArg]: readonly Value[], node: Node): BrowserPromise {
    const result = new BrowserPromise()
    const request = urlArg instanceof RequestValue ? urlArg : undefined
    const url = resolvedUrl(request?.url ?? urlArg, this.options.base, node)
    if (url.protocol !== "http:" && url.protocol !== "https:") throw new Boundary("Fetch needs a modeled HTTP or HTTPS URL.", node)
    if (this.options.base?.origin !== url.origin) throw new Boundary("Cross-origin fetch response handling is outside the declared local profile.", node)
    const init = initializer(initArg ?? request?.init, node)
    const method = init.get("method")
    if (method !== undefined && (typeof method !== "string" || !["GET", "HEAD", "POST"].includes(method.toUpperCase())))
      throw new Boundary("The response profile does not cover the request method.", node)
    if (init.has("signal") || init.get("redirect") === "manual") throw new Boundary("Aborted or manual redirect responses need a separate network transition profile.", node)
    url.hash = ""
    const status = this.options.bfcache.responseStatus ?? 200
    const delay = this.latency(node)
    const id = this.lifecycle.endpoint(url.href, node)
    this.queue.task("network", delay, `fetch response ${id}`, async () => {
      this.lifecycle.complete(url.href, id, status)
      this.queue.settle(result, new ResponseValue(status, new HeadersValue(undefined, node), undefined, url.href))
    })
    return result
  }

  response([body, init]: readonly Value[], node: Node): ResponseValue {
    const config = initializer(init, node)
    const status = Number(asPrimitive(config.get("status") ?? 200, node))
    if (!Number.isInteger(status) || status < 200 || status > 599) throw webError("RangeError")
    if (body !== null && body !== undefined && typeof body !== "string") throw new Boundary("The synthetic Response body needs a modeled literal string.", node)
    if (body != null && [204, 205, 304].includes(status)) throw webError("TypeError")
    return new ResponseValue(status, new HeadersValue(config.get("headers"), node), body ?? "", "")
  }

  request([input, init]: readonly Value[], node: Node): RequestValue {
    const previous = input instanceof RequestValue ? input : undefined
    const url = resolvedUrl(previous?.url ?? input, this.options.base, node)
    return new RequestValue(url.href, init ?? previous?.init)
  }

  socket([input, protocols]: readonly Value[], node: Node): SocketValue {
    const url = resolvedUrl(input, this.options.base, node)
    if (url.protocol === "https:") url.protocol = "wss:"
    if (url.protocol === "http:") url.protocol = "ws:"
    if ((url.protocol !== "ws:" && url.protocol !== "wss:") || url.hash !== "" || url.username !== "" || url.password !== "") throw webError("SyntaxError")
    const base = this.options.base
    if (base === undefined || url.host !== base.host || (base.protocol === "https:" && url.protocol !== "wss:"))
      throw new Boundary("WebSocket connection behavior needs a matching local server profile.", node)
    if (protocols !== undefined) throw new Boundary("WebSocket negotiation with subprotocols is outside the local profile.", node)
    const id = this.lifecycle.socket(url.href, node)
    const socket = new SocketValue(url.href, id)
    this.sockets.set(id, socket)
    this.queue.task("network", this.latency(node), `WebSocket open ${id}`, async () => {
      if (socket.state !== 0) return
      socket.state = 1
      this.lifecycle.opened(id)
      await this.event(socket, new EventValue("open", false, false), node)
    })
    return socket
  }

  applySocketRestoration(): void {
    if (!this.options.bfcache.socketNeedsReconnect || this.options.bfcache.socketStateOnRestore === "stale-open") return
    for (const [id, socket] of this.sockets) {
      if (socket.state !== 1) continue
      socket.state = 3
      this.lifecycle.close(id)
    }
  }

  read(receiver: Value, key: string, at: Node): { value: Value } | undefined {
    if (receiver instanceof HeadersValue && ["get", "set", "append", "has", "delete", "getSetCookie"].includes(key))
      return {
        value: new Native(`Headers.${key}`, async ([name, value], node, self) => {
          if (self !== receiver) throw webError("TypeError")
          if (key === "getSetCookie") return receiver.entries.get("set-cookie")?.slice() ?? []
          const [normalized] = headerParts(name, "", node)
          if (key === "get") return receiver.entries.get(normalized)?.join(", ") ?? null
          if (key === "has") return receiver.entries.has(normalized)
          if (key === "delete") receiver.entries.delete(normalized)
          else receiver.set(normalized, value, node, key === "append")
          return undefined
        }),
      }
    if (receiver instanceof ResponseValue) {
      if (key === "status") return { value: receiver.status }
      if (key === "ok") return { value: receiver.status >= 200 && receiver.status < 300 }
      if (key === "url") return { value: receiver.url }
      if (key === "headers") return { value: receiver.headers }
      if (key === "text" || key === "json")
        return {
          value: new Native(`Response.${key}`, async (_args, node, self) => {
            if (self !== receiver) throw webError("TypeError")
            if (receiver.body === undefined) throw new Boundary("The response body is outside the local status and timing profile.", node)
            if (key === "json") throw new Boundary("Reading this synthetic JSON response is outside the resource lifecycle projection.", node)
            return this.queue.fulfilled(receiver.body)
          }),
        }
    }
    if (receiver instanceof RequestValue && key === "url") return { value: receiver.url }
    if (receiver instanceof SocketValue) {
      if (key === "readyState") return { value: receiver.state }
      if (key === "url") return { value: receiver.url }
      if (key === "close")
        return {
          value: new Native("WebSocket.close", async ([code, reason], node, self) => {
            if (self !== receiver) throw webError("TypeError")
            if (code !== undefined) {
              const numeric = Number(asPrimitive(code, node))
              if (!Number.isInteger(numeric) || numeric < 0 || numeric > 65535) throw new Boundary("WebSocket close code wrapping is outside the local protocol model.", node)
              if (numeric !== 1000 && (numeric < 3000 || numeric > 4999)) throw webError("InvalidAccessError")
            }
            if (reason !== undefined && Buffer.byteLength(String(asPrimitive(reason, node)), "utf8") > 123) throw webError("SyntaxError")
            if (receiver.state >= 2) return undefined
            receiver.state = 2
            this.lifecycle.close(receiver.connection)
            this.queue.task("network", this.latency(at), `WebSocket close ${receiver.connection}`, async () => {
              receiver.state = 3
              await this.event(receiver, new EventValue("close", false, false), node)
            })
            return undefined
          }),
        }
    }
    return undefined
  }
}
