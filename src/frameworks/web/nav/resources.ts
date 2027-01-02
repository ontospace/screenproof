import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import type { ElementValue } from "./elements"
import { EventSignal, EventValue, type Events } from "./events"
import { Boundary, type Site } from "./model"
import type { BlobStore } from "./blob"
import type { Forms } from "./forms"
import type { Navigation } from "./policy"
import type { Scheduler } from "./schedule"
import { BrowserPromise, JavaScriptThrow, Native, RecordValue, type Value } from "./values"

class RequestValue extends RecordValue {
  constructor(
    readonly href: string,
    readonly method: string,
    readonly signal: EventSignal | undefined,
    readonly blobHandle: number | undefined
  ) {
    super("Request")
    this.fields.set("url", href)
    this.fields.set("method", method)
    this.fields.set("signal", signal)
  }
}

class ResponseValue extends RecordValue {
  constructor(readonly capturedObject: boolean) {
    super("Response")
  }
}

export class Resources {
  private readonly cached = new Set<string>()

  constructor(
    readonly blobs: BlobStore,
    readonly forms: Forms,
    readonly route: Navigation,
    readonly events: Events,
    readonly queue: Scheduler,
    readonly site: (node: Node) => Site,
    readonly base: () => string
  ) {}

  image(element: ElementValue, source: Value, site: Site, node: Node): void {
    const value = this.route.text(source, node)
    if (element.imageSource === value) return
    if (
      element.attrs.get("loading") === "lazy" ||
      element.attrs.has("srcset") ||
      element.ancestors.some((ancestor) => ancestor.tag === "picture") ||
      element.attrs.has("crossorigin")
    ) {
      this.blobs.uncertain(value, site, "This image uses a source selection, lazy-load, or cross-origin mode outside the eager image acquisition model.")
      return
    }
    if (element.image !== undefined) this.queue.settle(element.image, undefined, true)
    const request = new BrowserPromise()
    const version = ++element.imageGeneration
    element.imageSource = value
    element.image = request
    if (value === "") return
    const cached = this.cached.has(value)
    const result = async (loaded: boolean): Promise<void> => {
      if (element.imageGeneration !== version) return
      if (loaded) this.cached.add(value)
      this.queue.settle(request, undefined, !loaded)
      await this.events.dispatch(element, new EventValue(loaded ? "load" : "error", false, false), node)
    }
    if (cached) {
      this.queue.task("dom", 0, "cached image load event", async () => await result(true))
      return
    }
    this.queue.microtask("eager image source selection and request", async () => {
      if (element.imageGeneration !== version) return
      const tracked = this.blobs.tracks(value)
      const captured = tracked && this.blobs.acquire(value, "eager image request", site, this.queue.now)
      this.queue.task("network", 0, "image completion", async () => {
        const canLoad = !tracked || captured
        await result(canLoad && this.queue.decisions.select(2, "image decode succeeds or fails") === 0)
      })
    })
  }

  decode(element: ElementValue): BrowserPromise {
    if (element.image !== undefined) return element.image
    const result = new BrowserPromise()
    this.queue.settle(result, undefined, true)
    return result
  }

  request(args: readonly Value[], node: Node, build = true): RequestValue {
    const [input, options] = args
    const prior = input instanceof RequestValue ? input : undefined
    const projected = this.route.parse(prior?.href ?? input, this.base(), node)
    if (projected === undefined) throw new JavaScriptThrow(undefined, "TypeError")
    const url = projected.url
    if (url === undefined) throw new Boundary("An unrestricted fetch destination needs a host transport projection.", node)
    if (url.username !== "" || url.password !== "") throw new JavaScriptThrow(undefined, "TypeError")
    const fields = options instanceof RecordValue ? options.fields : undefined
    const method = String(fields?.get("method") ?? prior?.method ?? "GET").toUpperCase()
    if (!/^[!#$%&'*+.^_`|~0-9A-Z-]+$/.test(method) || ["CONNECT", "TRACE", "TRACK"].includes(method)) throw new JavaScriptThrow(undefined, "TypeError")
    if (["GET", "HEAD"].includes(method) && fields?.get("body") != null) throw new JavaScriptThrow(undefined, "TypeError")
    const signal = fields?.get("signal") ?? prior?.signal
    if (signal !== undefined && !(signal instanceof EventSignal)) throw new JavaScriptThrow(undefined, "TypeError")
    const capture = prior?.blobHandle ?? (build && method === "GET" ? this.blobs.capture(url.href, this.site(node), this.queue.now) : undefined)
    return new RequestValue(url.href, method, signal, capture)
  }

  read(receiver: Value, key: string, node: Node): { value: Value } | undefined {
    if (receiver instanceof ResponseValue && !receiver.capturedObject && key === "status") throw new Boundary("The exact HTTP status is an external transport input.", node)
    return undefined
  }

  fetch(args: readonly Value[], node: Node): BrowserPromise {
    const promise = new BrowserPromise()
    let request: RequestValue
    try {
      request = this.request(args, node, false)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      this.queue.settle(promise, error.value, true)
      return promise
    }
    const { signal } = request
    if (signal?.aborted) {
      this.queue.settle(promise, signal.fields.get("reason"), true)
      return promise
    }
    const url = new URL(request.href)
    const tracked = this.blobs.tracks(url.href)
    const site = this.site(node)
    if (url.protocol === "blob:" && !tracked) throw new Boundary("The Blob URL belongs to an unmodeled object URL store.", node)
    const captured = tracked && request.method === "GET" && this.blobs.acquire(url.href, "fetch request start", site, this.queue.now, request.blobHandle)
    const network = url.protocol === "http:" || url.protocol === "https:"
    const initiator = this.queue.context
    const name = `fetch ${request.method} ${url.pathname}`
    const finish =
      network && initiator.form !== undefined && initiator.attempt !== undefined ? this.forms.startAction(initiator.form, initiator.attempt, site, name, this.queue.now) : undefined
    const abort = (): void => {
      if (promise.state !== "pending") return
      finish?.(this.queue.now)
      this.queue.settle(promise, signal?.fields.get("reason"), true)
    }
    signal?.subscribers.add(abort)
    this.queue.task("network", 0, `${name} completion`, async () => {
      signal?.subscribers.delete(abort)
      if (promise.state !== "pending") return
      finish?.(this.queue.now)
      const outcome = tracked ? (captured ? 0 : 2) : network ? this.queue.decisions.select(3, "fetch returns success, HTTP failure, or network rejection") : 2
      const response = new ResponseValue(tracked)
      response.fields.set("ok", outcome === 0)
      if (tracked) response.fields.set("status", 200)
      response.fields.set("url", url.href)
      response.fields.set("blob", new Native("Response.blob", async () => this.queue.fulfilled(new RecordValue("FetchedBlob"))))
      response.fields.set(
        "text",
        new Native("Response.text", async (_args, from) => {
          throw new Boundary("The response text is outside the projected transport body.", from)
        })
      )
      response.fields.set(
        "json",
        new Native("Response.json", async (_args, from) => {
          throw new Boundary("The response JSON is outside the projected transport body.", from)
        })
      )
      this.queue.settle(promise, outcome === 2 ? undefined : response, outcome === 2)
    })
    return promise
  }
}
