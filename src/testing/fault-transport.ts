// Deterministic zero-dep fault-injection transport adapter and shared error classes.
import { nextPrngState, normalizeSeed, prngIndex } from "./prng"

/** Minimal request/response transport contract for fault injection. */
export interface TransportAdapter<Req = unknown, Res = unknown> {
  readonly send: (request: Req) => Promise<Res>
  readonly closeWebSocket?: (code: 1006 | 1012) => void
  readonly readStorage?: (key: string) => string | null
  readonly writeStorage?: (key: string, value: string) => void
}

/** Deterministic fault modes injected by `createFaultTransport`. */
export type FaultSpec =
  | { readonly kind: "dropReplyAfterCommit"; readonly onCall: number }
  | { readonly kind: "failWithStatus"; readonly onCall: number; readonly status: number; readonly message?: string }
  | { readonly kind: "reorderResponses"; readonly firstCall: number; readonly secondCall: number }
  | { readonly kind: "websocketClose"; readonly code: 1006 | 1012; readonly onCall: number }
  | { readonly kind: "storageQuotaError"; readonly onWrite: number }

/** Seeded probabilistic options for `createFaultTransport`. */
export interface FaultTransportOptions {
  readonly seed?: number
  readonly dropRate?: number
  readonly failRate?: number
  readonly failStatus?: number
}

/** Error thrown when a simulated `dropReplyAfterCommit` fault drops a committed response. */
export class DroppedReplyError extends Error {
  readonly code = "dropped-reply"
  readonly callIndex: number
  constructor(callIndex: number) {
    super(`Simulated dropped reply after commit on call #${callIndex}.`)
    this.name = "DroppedReplyError"
    this.callIndex = callIndex
  }
}

/** Error thrown when a simulated HTTP failure status is injected. */
export class InjectedStatusError extends Error {
  readonly status: number
  constructor(status: number, message?: string) {
    super(message ?? `Simulated transport failure (HTTP ${status}).`)
    this.name = "InjectedStatusError"
    this.status = status
  }
}

/** Error thrown when simulated storage persistence exceeds quota. */
export class StorageQuotaError extends Error {
  readonly code = "storage-quota"
  constructor() {
    super("Simulated storage quota failure.")
    this.name = "StorageQuotaError"
  }
}

/** Record of one call observed through a fault transport. */
export interface FaultEvent {
  readonly callIndex: number
  readonly faultApplied?: FaultSpec["kind"]
}

/** Wrapped transport exposing recorded fault events and counters. */
export interface FaultTransport<Req = unknown, Res = unknown> extends TransportAdapter<Req, Res> {
  readonly events: readonly FaultEvent[]
  readonly reset: () => void
}

export const DEFAULT_FAULT_SEED = 1337

/** Create a deterministic seeded Bernoulli predicate from a PRNG seed. */
export const makeSeededRoll = (seed: number): ((rate: number) => boolean) => {
  let state = normalizeSeed(Math.trunc(seed))
  return (rate: number): boolean => {
    if (rate <= 0) return false
    if (rate >= 1) return true
    state = nextPrngState(state)
    return prngIndex(state, 10_000) < Math.round(rate * 10_000)
  }
}

/** Wrap a transport adapter with deterministic fault injection for testing recovery and offline flows. */
export const createFaultTransport = <Req = unknown, Res = unknown>(
  inner: TransportAdapter<Req, Res>,
  faults: readonly FaultSpec[],
  options: FaultTransportOptions = {}
): FaultTransport<Req, Res> => {
  let calls = 0
  let writes = 0
  const events: FaultEvent[] = []
  let roll = makeSeededRoll(options.seed ?? DEFAULT_FAULT_SEED)
  type HeldEntry = {
    resolve: (val: Res) => void
    reject: (err: unknown) => void
    outcome: Promise<{ readonly ok: true; readonly value: Res } | { readonly ok: false; readonly err: unknown }>
  }
  const held = new Map<number, HeldEntry[]>()

  const findCallFault = <K extends "websocketClose" | "failWithStatus" | "dropReplyAfterCommit">(kind: K, callIndex: number): Extract<FaultSpec, { kind: K }> | undefined =>
    faults.find((f): f is Extract<FaultSpec, { kind: K }> => f.kind === kind && f.onCall === callIndex)

  const findReorderFault = (callIndex: number): Extract<FaultSpec, { kind: "reorderResponses" }> | undefined =>
    faults.find((f): f is Extract<FaultSpec, { kind: "reorderResponses" }> => f.kind === "reorderResponses" && f.firstCall === callIndex)

  const findWriteFault = (writeIndex: number): Extract<FaultSpec, { kind: "storageQuotaError" }> | undefined =>
    faults.find((f): f is Extract<FaultSpec, { kind: "storageQuotaError" }> => f.kind === "storageQuotaError" && f.onWrite === writeIndex)

  const send = async (request: Req): Promise<Res> => {
    calls += 1
    const idx = calls

    const wsFault = findCallFault("websocketClose", idx)
    if (wsFault) {
      inner.closeWebSocket?.(wsFault.code)
      events.push({ callIndex: idx, faultApplied: "websocketClose" })
    }

    const statusFault = findCallFault("failWithStatus", idx)
    if (statusFault) {
      events.push({ callIndex: idx, faultApplied: "failWithStatus" })
      throw new InjectedStatusError(statusFault.status, statusFault.message)
    }

    const dropFault = findCallFault("dropReplyAfterCommit", idx)
    if (dropFault) {
      await inner.send(request)
      events.push({ callIndex: idx, faultApplied: "dropReplyAfterCommit" })
      throw new DroppedReplyError(idx)
    }

    if (options.failRate !== undefined && roll(options.failRate)) {
      events.push({ callIndex: idx, faultApplied: "failWithStatus" })
      throw new InjectedStatusError(options.failStatus ?? 503)
    }

    if (options.dropRate !== undefined && roll(options.dropRate)) {
      await inner.send(request)
      events.push({ callIndex: idx, faultApplied: "dropReplyAfterCommit" })
      throw new DroppedReplyError(idx)
    }

    const reorder = findReorderFault(idx)
    if (reorder) {
      events.push({ callIndex: idx, faultApplied: "reorderResponses" })
      return new Promise<Res>((resolve, reject) => {
        const outcome = inner.send(request).then(
          (value) => ({ ok: true as const, value }),
          (err: unknown) => ({ ok: false as const, err })
        )
        const existing = held.get(reorder.secondCall) ?? []
        existing.push({ resolve, reject, outcome })
        held.set(reorder.secondCall, existing)
      })
    }

    const res = await inner.send(request)
    const waitingList = held.get(idx)
    if (waitingList) {
      held.delete(idx)
      for (const waiting of waitingList) {
        void waiting.outcome.then((settled) => {
          if (settled.ok) waiting.resolve(settled.value)
          else waiting.reject(settled.err)
        })
      }
    }
    events.push({ callIndex: idx })
    return res
  }

  const writeStorage = (key: string, value: string): void => {
    writes += 1
    const quota = findWriteFault(writes)
    if (quota) {
      events.push({ callIndex: writes, faultApplied: "storageQuotaError" })
      throw new StorageQuotaError()
    }
    inner.writeStorage?.(key, value)
  }

  return {
    send,
    ...(inner.closeWebSocket !== undefined ? { closeWebSocket: inner.closeWebSocket } : {}),
    ...(inner.readStorage !== undefined ? { readStorage: inner.readStorage } : {}),
    writeStorage,
    events,
    reset: () => {
      calls = 0
      writes = 0
      events.length = 0
      held.clear()
      roll = makeSeededRoll(options.seed ?? 1337)
    },
  }
}
