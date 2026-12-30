// lemmascript-exempt(io-adapter): Zero-dependency pure-CDP JSON-RPC client and page adapter over Node 22 native WebSocket.
import type { BrowserPageLike } from "./geometry-oracle"

/** Error returned when a CDP command fails, times out, or closes unexpectedly. */
export class CdpError extends Error {
  readonly code: number | undefined
  readonly method: string | undefined
  readonly data: unknown
  constructor(message: string, details?: { readonly code?: number; readonly method?: string; readonly data?: unknown }) {
    super(message)
    this.name = "CdpError"
    this.code = details?.code
    this.method = details?.method
    this.data = details?.data
  }
}

/** Options for establishing a CDP WebSocket connection. */
export interface CdpClientOptions {
  readonly timeoutMs?: number
  readonly connectTimeoutMs?: number
}

/** Raw CDP event payload delivered to event listeners. */
export interface CdpEventMessage {
  readonly method: string
  readonly params: Readonly<Record<string, unknown>>
  readonly sessionId?: string
}

/** Response headers recorded by `Network.responseReceived` during navigation. */
export interface CapturedResponseHeaders {
  readonly url: string
  readonly status: number
  readonly headers: Readonly<Record<string, string>>
}

interface PendingRequest {
  readonly method: string
  readonly resolve: (value: Record<string, unknown>) => void
  readonly reject: (error: CdpError) => void
  readonly timer: ReturnType<typeof setTimeout>
}

interface RawCdpEnvelope {
  readonly id?: number
  readonly method?: string
  readonly params?: Record<string, unknown>
  readonly sessionId?: string
  readonly result?: Record<string, unknown>
  readonly error?: { readonly code?: number; readonly message?: string; readonly data?: unknown }
}

const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)
const toErrorMessage = (e: unknown): string => (e instanceof Error ? e.message : String(e))

const parseEnvelope = (raw: unknown): RawCdpEnvelope | null => {
  if (typeof raw !== "string") return null
  try {
    const parsed: unknown = JSON.parse(raw)
    return isRecord(parsed) ? (parsed as RawCdpEnvelope) : null
  } catch {
    return null
  }
}

/** Minimal pure-CDP JSON-RPC client using Node 22 / Bun native global `WebSocket`. */
export class CdpClient {
  private readonly ws: WebSocket
  private readonly defaultTimeoutMs: number
  private nextId = 0
  private closed = false
  private readonly pending = new Map<number, PendingRequest>()
  private readonly listeners = new Map<string, Set<(event: CdpEventMessage) => void>>()

  private constructor(ws: WebSocket, defaultTimeoutMs: number) {
    this.ws = ws
    this.defaultTimeoutMs = defaultTimeoutMs
    this.ws.addEventListener("message", (event) => {
      this.handleMessage(event.data)
    })
    this.ws.addEventListener("close", () => {
      this.closed = true
      this.rejectAll(new CdpError("CDP WebSocket closed."))
    })
    this.ws.addEventListener("error", () => {
      if (!this.closed) this.rejectAll(new CdpError("CDP WebSocket encountered an error."))
    })
  }

  /** Open a CDP WebSocket connection to the given `ws://` or `wss://` endpoint. */
  static readonly connect = async (wsUrl: string, options: CdpClientOptions = {}): Promise<CdpClient> => {
    const timeoutMs = options.timeoutMs ?? 15_000
    const connectTimeoutMs = options.connectTimeoutMs ?? 10_000
    if (typeof WebSocket !== "function") {
      throw new CdpError("Global WebSocket is unavailable; Node >= 22.5 or Bun >= 1.4 is required.")
    }
    const ws = new WebSocket(wsUrl)
    await new Promise<void>((resolve, reject) => {
      const timer = setTimeout(() => {
        ws.close()
        reject(new CdpError(`Timed out connecting to CDP endpoint ${wsUrl} after ${connectTimeoutMs}ms.`))
      }, connectTimeoutMs)
      const onOpen = (): void => {
        clearTimeout(timer)
        ws.removeEventListener("error", onError)
        resolve()
      }
      const onError = (err: Event): void => {
        clearTimeout(timer)
        ws.removeEventListener("open", onOpen)
        reject(new CdpError(`Failed to connect to CDP endpoint ${wsUrl}: ${toErrorMessage(err)}`))
      }
      ws.addEventListener("open", onOpen, { once: true })
      ws.addEventListener("error", onError, { once: true })
    })
    return new CdpClient(ws, timeoutMs)
  }

  /** Return true when the underlying WebSocket is closed or closing. */
  readonly isClosed = (): boolean => this.closed || this.ws.readyState >= WebSocket.CLOSING

  /** Send a CDP command and wait for its correlated JSON-RPC response. */
  readonly send = async (method: string, params: Readonly<Record<string, unknown>> = {}, sessionId?: string, timeoutMs?: number): Promise<Record<string, unknown>> => {
    if (this.isClosed()) throw new CdpError(`Cannot send "${method}" on a closed CDP WebSocket.`, { method })
    const id = (this.nextId += 1)
    const effectiveTimeout = timeoutMs ?? this.defaultTimeoutMs
    const payload = JSON.stringify({ id, method, params, ...(sessionId !== undefined ? { sessionId } : {}) })
    return new Promise<Record<string, unknown>>((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id)
        reject(new CdpError(`CDP command "${method}" timed out after ${effectiveTimeout}ms.`, { method }))
      }, effectiveTimeout)
      this.pending.set(id, { method, resolve, reject, timer })
      try {
        this.ws.send(payload)
      } catch (error) {
        clearTimeout(timer)
        this.pending.delete(id)
        reject(new CdpError(`Failed to send CDP command "${method}": ${toErrorMessage(error)}`, { method }))
      }
    })
  }

  /** Subscribe to a CDP event name (or `"*"` for all events). Returns an unsubscribe function. */
  readonly on = (method: string, handler: (event: CdpEventMessage) => void): (() => void) => {
    let set = this.listeners.get(method)
    if (set === undefined) {
      set = new Set()
      this.listeners.set(method, set)
    }
    set.add(handler)
    return () => {
      set.delete(handler)
      if (set.size === 0) this.listeners.delete(method)
    }
  }

  /** Wait for the next matching CDP event or reject after `timeoutMs`. */
  readonly waitForEvent = async (method: string, predicate?: (event: CdpEventMessage) => boolean, timeoutMs?: number): Promise<CdpEventMessage> => {
    const effectiveTimeout = timeoutMs ?? this.defaultTimeoutMs
    return new Promise<CdpEventMessage>((resolve, reject) => {
      const timer = setTimeout(() => {
        unsubscribe()
        reject(new CdpError(`Timed out waiting for CDP event "${method}" after ${effectiveTimeout}ms.`, { method }))
      }, effectiveTimeout)
      const unsubscribe = this.on(method, (event) => {
        if (predicate !== undefined && !predicate(event)) return
        clearTimeout(timer)
        unsubscribe()
        resolve(event)
      })
    })
  }

  /** Close the WebSocket cleanly and reject all in-flight commands. */
  readonly close = async (): Promise<void> => {
    if (this.closed) return
    this.closed = true
    this.rejectAll(new CdpError("CDP client closed by caller."))
    if (this.ws.readyState >= WebSocket.CLOSING) return
    await new Promise<void>((resolve) => {
      const timer = setTimeout(resolve, 500)
      this.ws.addEventListener(
        "close",
        () => {
          clearTimeout(timer)
          resolve()
        },
        { once: true }
      )
      try {
        this.ws.close()
      } catch {
        clearTimeout(timer)
        resolve()
      }
    })
  }

  private readonly handleMessage = (raw: unknown): void => {
    const msg = parseEnvelope(raw)
    if (msg === null) return
    if (typeof msg.id === "number") {
      const req = this.pending.get(msg.id)
      if (req === undefined) return
      this.pending.delete(msg.id)
      clearTimeout(req.timer)
      if (msg.error !== undefined) {
        req.reject(new CdpError(msg.error.message ?? `CDP command "${req.method}" failed.`, { code: msg.error.code, method: req.method, data: msg.error.data }))
        return
      }
      req.resolve(msg.result ?? {})
      return
    }
    if (typeof msg.method === "string") {
      const event: CdpEventMessage = { method: msg.method, params: msg.params ?? {}, ...(msg.sessionId !== undefined ? { sessionId: msg.sessionId } : {}) }
      const exact = this.listeners.get(msg.method)
      if (exact !== undefined) for (const handler of exact) handler(event)
      const wildcard = this.listeners.get("*")
      if (wildcard !== undefined) for (const handler of wildcard) handler(event)
    }
  }

  private readonly rejectAll = (error: CdpError): void => {
    for (const [id, req] of this.pending.entries()) {
      clearTimeout(req.timer)
      req.reject(error)
      this.pending.delete(id)
    }
  }
}

/** Extended CDP-backed page interface implementing `BrowserPageLike`. */
export interface CdpPage extends BrowserPageLike {
  readonly sessionId: string
  readonly client: CdpClient
  readonly send: (method: string, params?: Readonly<Record<string, unknown>>) => Promise<Record<string, unknown>>
  readonly navigate: (targetUrl: string, timeoutMs?: number) => Promise<void>
  readonly reload: (timeoutMs?: number) => Promise<void>
  readonly setViewport: (width: number, height: number, deviceScaleFactor?: number) => Promise<void>
  readonly screenshotPngBase64: () => Promise<string>
  readonly checkpoint: () => Promise<void>
  readonly restore: () => Promise<void>
  readonly getCapturedResponses: () => readonly CapturedResponseHeaders[]
}

const normalizeHeaderMap = (raw: unknown): Record<string, string> => {
  const out: Record<string, string> = {}
  if (!isRecord(raw)) return out
  for (const [k, v] of Object.entries(raw)) {
    if (typeof v === "string") out[k.toLowerCase()] = v
    else if (Array.isArray(v)) out[k.toLowerCase()] = v.map(String).join(", ")
  }
  return out
}

const extractExceptionText = (details: Record<string, unknown>): string => {
  const exc = details.exception
  if (isRecord(exc) && typeof exc.description === "string") return exc.description
  return typeof details.text === "string" ? details.text : "Runtime.evaluate threw an exception."
}

/** Create a high-level `CdpPage` wrapper bound to an attached flattened CDP target session. */
export const createCdpPage = (client: CdpClient, sessionId: string): CdpPage => {
  let currentUrl = "about:blank"
  const capturedResponses: CapturedResponseHeaders[] = []

  client.on("Network.responseReceived", (event) => {
    if (event.sessionId !== sessionId) return
    const response = event.params.response
    if (!isRecord(response)) return
    capturedResponses.push({
      url: typeof response.url === "string" ? response.url : "",
      status: typeof response.status === "number" ? response.status : 0,
      headers: normalizeHeaderMap(response.headers),
    })
  })

  const send = async (method: string, params: Readonly<Record<string, unknown>> = {}): Promise<Record<string, unknown>> => client.send(method, params, sessionId)

  const evaluate = async <T>(fn: string | ((...args: never[]) => T | Promise<T>), arg?: unknown): Promise<T> => {
    const expression = typeof fn === "string" ? fn : `(${fn.toString()})(${arg === undefined ? "" : JSON.stringify(arg)})`
    const res = await send("Runtime.evaluate", { expression, returnByValue: true, awaitPromise: true })
    if (isRecord(res.exceptionDetails)) {
      throw new CdpError(extractExceptionText(res.exceptionDetails), { method: "Runtime.evaluate", data: res.exceptionDetails })
    }
    return isRecord(res.result) ? (res.result.value as T) : (undefined as T)
  }

  const navigate = async (targetUrl: string, timeoutMs = 15_000): Promise<void> => {
    const loadPromise = client.waitForEvent("Page.loadEventFired", (ev) => ev.sessionId === sessionId, timeoutMs)
    const navRes = await send("Page.navigate", { url: targetUrl })
    if (typeof navRes.errorText === "string" && navRes.errorText.length > 0) {
      throw new CdpError(`Navigation to "${targetUrl}" failed: ${navRes.errorText}`, { method: "Page.navigate" })
    }
    await loadPromise
    currentUrl = targetUrl
  }

  const reload = async (timeoutMs = 15_000): Promise<void> => {
    const loadPromise = client.waitForEvent("Page.loadEventFired", (ev) => ev.sessionId === sessionId, timeoutMs)
    await send("Page.reload", { ignoreCache: true })
    await loadPromise
  }

  const click = async (selector: string): Promise<void> => {
    const ok = await evaluate<boolean>(
      `(() => { const el = document.querySelector(${JSON.stringify(selector)}); if (!el) return false; if (typeof el.scrollIntoView === "function") el.scrollIntoView({ block: "center", inline: "center" }); if (typeof el.click === "function") el.click(); return true; })()`
    )
    if (!ok) throw new CdpError(`Selector not found for click: ${selector}`, { method: "click" })
  }

  return {
    sessionId,
    client,
    send,
    evaluate,
    navigate,
    reload,
    click,
    waitForTimeout: (ms) =>
      new Promise<void>((resolve) => {
        setTimeout(resolve, ms)
      }),
    setViewport: async (width, height, deviceScaleFactor = 1) => {
      await send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor, mobile: width <= 480 })
    },
    screenshotPngBase64: async () => {
      const res = await send("Page.captureScreenshot", { format: "png" })
      return typeof res.data === "string" ? res.data : ""
    },
    checkpoint: async () => {
      await send("Blood.checkpoint", {})
    },
    restore: async () => {
      await send("Blood.restore", {})
    },
    url: () => currentUrl,
    getCapturedResponses: () => capturedResponses,
  }
}

/** Connect to a CDP browser WebSocket, attach to a page target, and enable core domains. */
export const connectCdpPage = async (wsUrl: string, options: CdpClientOptions = {}): Promise<CdpPage> => {
  const client = await CdpClient.connect(wsUrl, options)
  const targetsRes = await client.send("Target.getTargets", {})
  const infos = Array.isArray(targetsRes.targetInfos) ? targetsRes.targetInfos : []
  let targetId: string | undefined
  for (const info of infos) {
    if (isRecord(info) && info.type === "page" && typeof info.targetId === "string") {
      targetId = info.targetId
      break
    }
  }
  if (targetId === undefined) {
    const created = await client.send("Target.createTarget", { url: "about:blank" })
    if (typeof created.targetId !== "string") {
      await client.close()
      throw new CdpError("Unable to create a page target via CDP.")
    }
    targetId = created.targetId
  }
  const attached = await client.send("Target.attachToTarget", { targetId, flatten: true })
  if (typeof attached.sessionId !== "string") {
    await client.close()
    throw new CdpError("Target.attachToTarget did not return a sessionId.")
  }
  const page = createCdpPage(client, attached.sessionId)
  await page.send("Page.enable", {})
  await page.send("DOM.enable", {})
  await page.send("CSS.enable", {})
  await page.send("Runtime.enable", {})
  try {
    await page.send("Network.enable", {})
  } catch {
    // Some minimal targets omit Network.enable; continue with core domains active.
  }
  return page
}
