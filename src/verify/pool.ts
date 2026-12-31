// lemmascript-exempt(io-adapter): Bounded async worker pool respecting SCREENPROOF_JOBS/ONTO_JOBS with AbortSignal cancellation.

/** Options controlling `createWorkerPool` and `runPool`. */
export interface WorkerPoolOptions {
  readonly concurrency?: number
  readonly signal?: AbortSignal
}

/** Error thrown when a queued or running task is cancelled via `AbortSignal`. */
export class PoolAbortedError extends Error {
  constructor(message = "Worker pool task aborted") {
    super(message)
    this.name = "PoolAbortedError"
  }
}

/** Bounded async worker pool interface with clean cancellation. */
export interface WorkerPool {
  readonly concurrency: number
  readonly run: <T>(task: (signal: AbortSignal) => Promise<T>, signal?: AbortSignal) => Promise<T>
  readonly cancelAll: (reason?: unknown) => void
  readonly activeCount: () => number
  readonly pendingCount: () => number
}

const parsePositiveInt = (raw: string | undefined): number | undefined => {
  if (raw === undefined || raw.trim().length === 0) return undefined
  const parsed = Number.parseInt(raw.trim(), 10)
  return Number.isFinite(parsed) && parsed > 0 ? parsed : undefined
}

/**
 * Resolve worker concurrency from explicit value, `SCREENPROOF_JOBS`, `ONTO_JOBS`, or default `2`.
 */
export const resolvePoolConcurrency = (explicit?: number): number => {
  if (explicit !== undefined && Number.isFinite(explicit) && explicit >= 1) return Math.floor(explicit)
  const envJobs = parsePositiveInt(process.env.SCREENPROOF_JOBS) ?? parsePositiveInt(process.env.ONTO_JOBS)
  return envJobs ?? 2
}

interface QueuedTask {
  readonly execute: () => void
  readonly cancel: (reason: unknown) => void
}

const linkAbortSignals = (
  parent: AbortSignal | undefined,
  child: AbortSignal | undefined
): {
  readonly controller: AbortController
  readonly cleanup: () => void
} => {
  const controller = new AbortController()
  const onParentAbort = (): void => {
    controller.abort(parent?.reason ?? new PoolAbortedError())
  }
  const onChildAbort = (): void => {
    controller.abort(child?.reason ?? new PoolAbortedError())
  }
  if (parent?.aborted) onParentAbort()
  else parent?.addEventListener("abort", onParentAbort, { once: true })
  if (child?.aborted) onChildAbort()
  else child?.addEventListener("abort", onChildAbort, { once: true })
  return {
    controller,
    cleanup: () => {
      parent?.removeEventListener("abort", onParentAbort)
      child?.removeEventListener("abort", onChildAbort)
    },
  }
}

/** Create a bounded async worker pool honoring `SCREENPROOF_JOBS` / `ONTO_JOBS` (default 2). */
export const createWorkerPool = (opts: WorkerPoolOptions = {}): WorkerPool => {
  const concurrency = resolvePoolConcurrency(opts.concurrency)
  const poolController = new AbortController()
  const queue: QueuedTask[] = []
  let active = 0

  const cancelAll = (reason?: unknown): void => {
    const err = reason ?? new PoolAbortedError("Worker pool cancelled")
    if (!poolController.signal.aborted) poolController.abort(err)
    while (queue.length > 0) {
      const item = queue.shift()
      item?.cancel(err)
    }
  }

  if (opts.signal !== undefined) {
    if (opts.signal.aborted) cancelAll(opts.signal.reason)
    else opts.signal.addEventListener("abort", () => cancelAll(opts.signal?.reason), { once: true })
  }

  const pump = (): void => {
    while (active < concurrency && queue.length > 0) {
      if (poolController.signal.aborted) {
        cancelAll(poolController.signal.reason)
        return
      }
      const next = queue.shift()
      if (next !== undefined) {
        active += 1
        next.execute()
      }
    }
  }

  const run = <T>(task: (signal: AbortSignal) => Promise<T>, signal?: AbortSignal): Promise<T> => {
    const linked = linkAbortSignals(poolController.signal, signal)
    if (linked.controller.signal.aborted) {
      linked.cleanup()
      const reason = linked.controller.signal.reason
      return Promise.reject(reason instanceof Error ? reason : new PoolAbortedError(String(reason)))
    }
    return new Promise<T>((resolve, reject) => {
      let settled = false
      const settle = (fn: () => void): void => {
        if (settled) return
        settled = true
        linked.cleanup()
        fn()
      }
      const queued: QueuedTask = {
        execute: () => {
          if (linked.controller.signal.aborted) {
            active -= 1
            const reason = linked.controller.signal.reason
            settle(() => reject(reason instanceof Error ? reason : new PoolAbortedError(String(reason))))
            pump()
            return
          }
          let outcome: Promise<T>
          try {
            outcome = Promise.resolve(task(linked.controller.signal))
          } catch (err: unknown) {
            outcome = Promise.reject(err)
          }
          outcome.then(
            (val) => {
              active -= 1
              settle(() => resolve(val))
              pump()
            },
            (err: unknown) => {
              active -= 1
              settle(() => reject(err))
              pump()
            }
          )
        },
        cancel: (reason) => {
          settle(() => reject(reason instanceof Error ? reason : new PoolAbortedError(String(reason))))
        },
      }
      queue.push(queued)
      pump()
    })
  }

  return {
    concurrency,
    run,
    cancelAll,
    activeCount: () => active,
    pendingCount: () => queue.length,
  }
}

/** Run `worker` across all `items` with bounded concurrency and clean cancellation. */
export const runPool = async <T, R>(
  items: readonly T[],
  worker: (item: T, index: number, signal: AbortSignal) => Promise<R>,
  opts: WorkerPoolOptions = {}
): Promise<readonly R[]> => {
  if (items.length === 0) return []
  const pool = createWorkerPool(opts)
  const results = new Array<R>(items.length)
  const tasks = items.map((item, idx) =>
    pool.run(async (sig) => {
      const value = await worker(item, idx, sig)
      results[idx] = value
    })
  )
  try {
    await Promise.all(tasks)
  } catch (err) {
    pool.cancelAll(err)
    await Promise.allSettled(tasks)
    throw err
  }
  return results
}
