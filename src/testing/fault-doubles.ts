// Deterministic zero-dep fault-injection doubles for WebSocket, storage, and virtual clock.
import {
  DEFAULT_FAULT_SEED,
  DroppedReplyError,
  InjectedStatusError,
  StorageQuotaError,
  createFaultTransport,
  makeSeededRoll,
  type FaultEvent,
  type FaultSpec,
  type FaultTransport,
  type FaultTransportOptions,
  type TransportAdapter,
} from "./fault-transport"
import { nextPrngState, normalizeSeed, prngIndex } from "./prng"

export { DroppedReplyError, InjectedStatusError, StorageQuotaError, createFaultTransport }
export type { FaultEvent, FaultSpec, FaultTransport, FaultTransportOptions, TransportAdapter }

/** Configuration for `createFaultWebSocket`. */
export interface FaultWebSocketOptions {
  readonly seed?: number
  readonly dropRate?: number
  readonly duplicateRate?: number
  readonly closeOnSend?: number
  readonly closeCode?: 1000 | 1006 | 1012
}

/** Event recorded by `FaultWebSocket`. */
export interface FaultWebSocketEvent {
  readonly kind: "open" | "send" | "receive" | "drop" | "duplicate" | "close"
  readonly payload?: string
  readonly code?: number
}

/** Deterministic simulated WebSocket double for testing disconnects, drops, and duplicates. */
export interface FaultWebSocket {
  readonly readyState: () => "connecting" | "open" | "closed"
  readonly connect: () => void
  readonly send: (payload: string) => void
  readonly receive: (payload: string) => void
  readonly close: (code?: number, reason?: string) => void
  readonly reconnect: () => void
  readonly dropNext: (count?: number) => void
  readonly onOpen: (handler: () => void) => () => void
  readonly onMessage: (handler: (payload: string) => void) => () => void
  readonly onClose: (handler: (code: number, reason: string) => void) => () => void
  readonly sent: readonly string[]
  readonly received: readonly string[]
  readonly events: readonly FaultWebSocketEvent[]
  readonly reset: () => void
}

const DEFAULT_FLUSH_MAX_FIRES = 1000

/** Create a seeded, deterministic WebSocket fault double. */
export const createFaultWebSocket = (options: FaultWebSocketOptions = {}): FaultWebSocket => {
  let state: "connecting" | "open" | "closed" = "connecting"
  let sendCount = 0
  let dropRemaining = 0
  let roll = makeSeededRoll(options.seed ?? DEFAULT_FAULT_SEED)
  const sent: string[] = []
  const received: string[] = []
  const events: FaultWebSocketEvent[] = []
  const openHandlers = new Set<() => void>()
  const msgHandlers = new Set<(payload: string) => void>()
  const closeHandlers = new Set<(code: number, reason: string) => void>()

  const shouldDrop = (payload: string): boolean => {
    if (dropRemaining > 0) {
      dropRemaining -= 1
      events.push({ kind: "drop", payload })
      return true
    }
    if (options.dropRate !== undefined && roll(options.dropRate)) {
      events.push({ kind: "drop", payload })
      return true
    }
    return false
  }

  const connect = (): void => {
    state = "open"
    events.push({ kind: "open" })
    for (const h of openHandlers) h()
  }

  const close = (code: number = options.closeCode ?? 1006, reason = "Simulated close"): void => {
    if (state === "closed") return
    state = "closed"
    events.push({ kind: "close", code })
    for (const h of closeHandlers) h(code, reason)
  }

  const send = (payload: string): void => {
    if (state !== "open") throw new Error("FaultWebSocket is not open.")
    sendCount += 1
    if (options.closeOnSend !== undefined && sendCount === options.closeOnSend) {
      close(options.closeCode ?? 1006, "Simulated close on send")
      return
    }
    if (shouldDrop(payload)) return
    sent.push(payload)
    events.push({ kind: "send", payload })
    if (options.duplicateRate !== undefined && roll(options.duplicateRate)) {
      sent.push(payload)
      events.push({ kind: "duplicate", payload })
    }
  }

  const receive = (payload: string): void => {
    if (state !== "open") return
    if (shouldDrop(payload)) return
    received.push(payload)
    events.push({ kind: "receive", payload })
    for (const h of msgHandlers) h(payload)
    if (options.duplicateRate !== undefined && roll(options.duplicateRate)) {
      received.push(payload)
      events.push({ kind: "duplicate", payload })
      for (const h of msgHandlers) h(payload)
    }
  }

  return {
    readyState: () => state,
    connect,
    send,
    receive,
    close,
    reconnect: () => {
      state = "connecting"
      connect()
    },
    dropNext: (count = 1) => {
      dropRemaining += Math.max(0, Math.trunc(count))
    },
    onOpen: (h) => {
      openHandlers.add(h)
      return () => {
        openHandlers.delete(h)
      }
    },
    onMessage: (h) => {
      msgHandlers.add(h)
      return () => {
        msgHandlers.delete(h)
      }
    },
    onClose: (h) => {
      closeHandlers.add(h)
      return () => {
        closeHandlers.delete(h)
      }
    },
    sent,
    received,
    events,
    reset: () => {
      state = "connecting"
      sendCount = 0
      dropRemaining = 0
      roll = makeSeededRoll(options.seed ?? DEFAULT_FAULT_SEED)
      sent.length = 0
      received.length = 0
      events.length = 0
    },
  }
}

/** Configuration for `createFaultStorage`. */
export interface FaultStorageOptions {
  readonly seed?: number
  readonly quotaBytes?: number
  readonly failOnWrite?: number
  readonly dropWriteRate?: number
  readonly corruptOnReadRate?: number
}

/** Event recorded by `FaultStorage`. */
export interface FaultStorageEvent {
  readonly kind: "read" | "write" | "remove" | "clear" | "quota" | "drop" | "corrupt"
  readonly key?: string
}

/** Deterministic simulated key-value storage double with quota, drop, and corruption faults. */
export interface FaultStorage {
  readonly getItem: (key: string) => string | null
  readonly setItem: (key: string, value: string) => void
  readonly removeItem: (key: string) => void
  readonly clear: () => void
  readonly keys: () => readonly string[]
  readonly snapshot: () => Readonly<Record<string, string>>
  readonly events: readonly FaultStorageEvent[]
  readonly reset: () => void
}

/** Create a seeded, deterministic key-value storage fault double. */
export const createFaultStorage = (options: FaultStorageOptions = {}): FaultStorage => {
  const data = new Map<string, string>()
  const events: FaultStorageEvent[] = []
  let writes = 0
  let roll = makeSeededRoll(options.seed ?? DEFAULT_FAULT_SEED)

  const usedBytes = (skipKey?: string): number => {
    let total = 0
    for (const [k, v] of data.entries()) {
      if (k !== skipKey) total += k.length + v.length
    }
    return total
  }

  return {
    getItem: (key) => {
      const value = data.get(key) ?? null
      if (value !== null && options.corruptOnReadRate !== undefined && roll(options.corruptOnReadRate)) {
        events.push({ kind: "corrupt", key })
        return `${value.slice(0, Math.max(0, value.length - 1))}?`
      }
      events.push({ kind: "read", key })
      return value
    },
    setItem: (key, value) => {
      writes += 1
      if (options.failOnWrite !== undefined && writes === options.failOnWrite) {
        events.push({ kind: "quota", key })
        throw new StorageQuotaError()
      }
      if (options.quotaBytes !== undefined && usedBytes(key) + key.length + value.length > options.quotaBytes) {
        events.push({ kind: "quota", key })
        throw new StorageQuotaError()
      }
      if (options.dropWriteRate !== undefined && roll(options.dropWriteRate)) {
        events.push({ kind: "drop", key })
        return
      }
      data.set(key, value)
      events.push({ kind: "write", key })
    },
    removeItem: (key) => {
      data.delete(key)
      events.push({ kind: "remove", key })
    },
    clear: () => {
      data.clear()
      events.push({ kind: "clear" })
    },
    keys: () => [...data.keys()].sort(),
    snapshot: () => Object.fromEntries([...data.entries()].sort(([a], [b]) => a.localeCompare(b))),
    events,
    reset: () => {
      data.clear()
      events.length = 0
      writes = 0
      roll = makeSeededRoll(options.seed ?? DEFAULT_FAULT_SEED)
    },
  }
}

/** Configuration for `createFaultClock`. */
export interface FaultClockOptions {
  readonly startMs?: number
  readonly seed?: number
  readonly jitterMs?: number
}

/** Event recorded by `FaultClock`. */
export interface FaultClockEvent {
  readonly kind: "schedule" | "fire" | "cancel" | "tick" | "jump"
  readonly atMs: number
  readonly timerId?: number
}

/** Deterministic virtual clock double supporting timers, intervals, jitter, and clock jumps. */
export interface FaultClock {
  readonly now: () => number
  readonly setTimeout: (cb: () => void, delayMs: number) => number
  readonly clearTimeout: (id: number) => void
  readonly setInterval: (cb: () => void, intervalMs: number) => number
  readonly clearInterval: (id: number) => void
  readonly tick: (ms: number) => number
  readonly tickNext: () => boolean
  readonly flush: (maxFires?: number) => number
  readonly jump: (ms: number) => void
  readonly pendingCount: () => number
  readonly events: readonly FaultClockEvent[]
  readonly reset: () => void
}

interface TimerTask {
  readonly id: number
  dueMs: number
  readonly intervalMs?: number
  readonly cb: () => void
}

/** Create a seeded, deterministic virtual clock fault double. */
export const createFaultClock = (options: FaultClockOptions = {}): FaultClock => {
  const initialMs = options.startMs ?? 0
  const maxJitter = Math.max(0, Math.trunc(options.jitterMs ?? 0))
  let currentMs = initialMs
  let nextId = 1
  let rng = normalizeSeed(Math.trunc(options.seed ?? DEFAULT_FAULT_SEED))
  const tasks = new Map<number, TimerTask>()
  const events: FaultClockEvent[] = []

  const jitter = (): number => {
    if (maxJitter === 0) return 0
    rng = nextPrngState(rng)
    return prngIndex(rng, maxJitter + 1)
  }

  const nextTask = (): TimerTask | undefined => {
    let best: TimerTask | undefined
    for (const task of tasks.values()) {
      if (best === undefined || task.dueMs < best.dueMs || (task.dueMs === best.dueMs && task.id < best.id)) {
        best = task
      }
    }
    return best
  }

  const fireTask = (task: TimerTask): void => {
    currentMs = task.dueMs
    if (task.intervalMs !== undefined) {
      task.dueMs = currentMs + task.intervalMs + jitter()
    } else {
      tasks.delete(task.id)
    }
    events.push({ kind: "fire", atMs: currentMs, timerId: task.id })
    task.cb()
  }

  const scheduleTask = (cb: () => void, delayMs: number, intervalMs?: number): number => {
    const id = nextId++
    const dueMs = currentMs + delayMs + jitter()
    tasks.set(id, { id, dueMs, ...(intervalMs !== undefined ? { intervalMs } : {}), cb })
    events.push({ kind: "schedule", atMs: dueMs, timerId: id })
    return id
  }

  const cancelTask = (id: number): void => {
    if (tasks.delete(id)) events.push({ kind: "cancel", atMs: currentMs, timerId: id })
  }

  return {
    now: () => currentMs,
    setTimeout: (cb, delayMs) => scheduleTask(cb, Math.max(0, Math.trunc(delayMs))),
    clearTimeout: cancelTask,
    setInterval: (cb, intervalMs) => {
      const safeInterval = Math.max(1, Math.trunc(intervalMs))
      return scheduleTask(cb, safeInterval, safeInterval)
    },
    clearInterval: cancelTask,
    tick: (ms) => {
      const target = currentMs + Math.max(0, ms)
      let fired = 0
      while (true) {
        const task = nextTask()
        if (task === undefined || task.dueMs > target) break
        fireTask(task)
        fired += 1
      }
      currentMs = target
      events.push({ kind: "tick", atMs: currentMs })
      return fired
    },
    tickNext: () => {
      const task = nextTask()
      if (task === undefined) return false
      fireTask(task)
      return true
    },
    flush: (maxFires = DEFAULT_FLUSH_MAX_FIRES) => {
      let fired = 0
      while (fired < maxFires) {
        const task = nextTask()
        if (task === undefined) break
        fireTask(task)
        fired += 1
      }
      return fired
    },
    jump: (ms) => {
      currentMs += ms
      events.push({ kind: "jump", atMs: currentMs })
    },
    pendingCount: () => tasks.size,
    events,
    reset: () => {
      currentMs = initialMs
      nextId = 1
      rng = normalizeSeed(Math.trunc(options.seed ?? DEFAULT_FAULT_SEED))
      tasks.clear()
      events.length = 0
    },
  }
}
