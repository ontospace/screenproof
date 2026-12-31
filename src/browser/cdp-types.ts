// lemmascript-exempt(io-adapter): Shared CDP error class and protocol payload types.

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

export interface PendingRequest {
  readonly method: string
  readonly resolve: (value: Record<string, unknown>) => void
  readonly reject: (error: CdpError) => void
  readonly timer: ReturnType<typeof setTimeout>
}

export interface PendingWaiter {
  readonly reject: (error: CdpError) => void
}
