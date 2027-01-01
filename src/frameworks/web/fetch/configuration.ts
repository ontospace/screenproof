import type { AnalysisInput } from "../../../kernel/analysis"
import { ABORT, BODY, CORS, LOCK, ORIGIN, STATUS, TEXT } from "./model"

export interface PreflightInput {
  readonly status: number
  readonly headers: Readonly<Record<string, string>>
  readonly delayMs: number
}
export interface ResponseInput {
  readonly status: number
  readonly headers: Readonly<Record<string, string>>
  readonly chunks: readonly Uint8Array[] | null
  readonly delayMs: number
  readonly networkError: boolean
  readonly preflight?: PreflightInput
}

export interface FetchConfiguration {
  readonly base: URL
  readonly sandboxed: boolean
  readonly routes: ReadonlyMap<string, readonly ResponseInput[]>
  readonly commitAfterAbort: boolean
  readonly timerSlackMs: number
}

const record = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value)

const responseHeaders = (headers: Record<string, unknown>): Record<string, string> => {
  const list = new globalThis.Headers()
  for (const [key, header] of Object.entries(headers)) {
    if (typeof header !== "string") throw new TypeError("Fetch response scenario headers must have string values.")
    list.append(key, header)
  }
  return Object.fromEntries(list)
}

const preflightResponse = (value: unknown): PreflightInput | undefined => {
  if (value === undefined) return undefined
  if (!record(value)) throw new TypeError("A CORS preflight response scenario must be a record.")
  const { status = 204, headers = {}, delayMs = 0 } = value
  if (
    typeof status !== "number" ||
    !Number.isInteger(status) ||
    status < 200 ||
    status > 599 ||
    !record(headers) ||
    typeof delayMs !== "number" ||
    !Number.isSafeInteger(delayMs) ||
    delayMs < 0 ||
    delayMs > 2147483647
  )
    throw new TypeError("A CORS preflight needs a bounded status, header map and delay.")
  return { status, headers: responseHeaders(headers), delayMs }
}

const response = (value: unknown): ResponseInput => {
  if (!record(value)) throw new TypeError("Each Fetch response scenario must be a record.")
  const { status = 200, headers = {}, delayMs = 0, body, chunks, preflight, networkError = false } = value
  if (
    typeof status !== "number" ||
    !Number.isInteger(status) ||
    status < 200 ||
    status > 599 ||
    !record(headers) ||
    typeof delayMs !== "number" ||
    !Number.isSafeInteger(delayMs) ||
    delayMs < 0 ||
    delayMs > 2147483647 ||
    typeof networkError !== "boolean"
  ) {
    throw new TypeError("A Fetch scenario needs a status (200–599), literal headers, an optional delay, and an optional network error.")
  }
  let pieces: Uint8Array[] | null = null
  if (body !== undefined && body !== null) {
    if (typeof body !== "string") throw new TypeError("A Fetch scenario body must be a string or null.")
    pieces = [new globalThis.TextEncoder().encode(body)]
  }
  if (chunks !== undefined) {
    if (body !== undefined || !Array.isArray(chunks) || chunks.length > 24) throw new TypeError("Specify either a string body or up to 24 byte chunks.")
    const bytes = (part: unknown): Uint8Array => {
      if (!Array.isArray(part) || part.length > 4096 || part.some((entry) => typeof entry !== "number" || !Number.isInteger(entry) || entry < 0 || entry > 255))
        throw new TypeError("Fetch response chunks must be arrays of at most 4096 bytes.")
      return new Uint8Array(part as readonly number[])
    }
    pieces = chunks.map((part: unknown) => bytes(part))
  }
  if ([204, 205, 304].includes(status) && pieces !== null) throw new TypeError("A null-body HTTP status cannot carry response body bytes.")
  return { status, headers: responseHeaders(headers), chunks: pieces, delayMs, networkError, preflight: preflightResponse(preflight) }
}

export const fetchConfiguration = (options: AnalysisInput["options"]): FetchConfiguration => {
  const all = Object.assign({}, ...[BODY, LOCK, STATUS, CORS, ORIGIN, ABORT, TEXT].flatMap((id) => options?.get(id) ?? [])) as Readonly<Record<string, unknown>>
  const { baseURL = "https://screenproof.invalid/", sandboxed = false, routes = {}, commitAfterAbort = true, timerSlackMs = 0 } = all
  if (
    typeof baseURL !== "string" ||
    typeof sandboxed !== "boolean" ||
    !record(routes) ||
    typeof commitAfterAbort !== "boolean" ||
    typeof timerSlackMs !== "number" ||
    !Number.isInteger(timerSlackMs) ||
    timerSlackMs < 0 ||
    timerSlackMs > 8
  )
    throw new TypeError("Fetch options require a baseURL, sandbox state, response routes, and a boolean observable-commit policy.")
  const base = new globalThis.URL(baseURL)
  if (base.protocol !== "http:" && base.protocol !== "https:") throw new TypeError("A Fetch scenario baseURL must be an HTTP(S) document URL.")
  const entries = new Map<string, readonly ResponseInput[]>()
  for (const [path, route] of Object.entries(routes)) {
    const url = new globalThis.URL(path, base)
    if (url.protocol !== "http:" && url.protocol !== "https:") throw new TypeError("Fetch scenario routes must use HTTP(S).")
    url.hash = ""
    const values = Array.isArray(route) ? route.map(response) : [response(route)]
    if (values.length === 0 || values.length > 16) throw new TypeError("A Fetch scenario route needs one to sixteen responses.")
    entries.set(url.href, values)
  }
  return { base, sandboxed, routes: entries, commitAfterAbort, timerSlackMs }
}
