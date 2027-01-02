// A JS deadline alone leaves Z3 solving after the caller has returned.
// Cancel only the request that lost the race. A shared cold-start probe
// is owned by its bootstrap, never by one of its waiters.
type Outcome<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly aborted: boolean; readonly queued?: true }
const draining = new Set<symbol>()
export const hasUnsettledSolverTasks = () => draining.size !== 0

// The outer pool releases a slot when the caller gets its timeout. Native
// workers release theirs only when their promises settle. Reserve one new
// submission per outstanding cancellation. Other pool slots can still make
// progress, in FIFO order, without this layer guessing the pool's size.
const waiting = new Set<() => void>()
const dispatch = () => {
  for (const launch of waiting) {
    if (waiting.size <= draining.size) return
    waiting.delete(launch)
    launch()
  }
}

export const runNativeTask = <T>(start: (signal: AbortSignal) => Promise<T>, timeoutMs: number, caller?: AbortSignal): Promise<Outcome<T>> => {
  if (caller?.aborted) return Promise.resolve({ ok: false, aborted: true })
  return new Promise((resolve, reject) => {
    const controller = new AbortController()
    const id = Symbol()
    let finished = false
    const detach = () => {
      clearTimeout(timer)
      caller?.removeEventListener("abort", onAbort)
    }
    const stop = (aborted: boolean) => {
      if (finished) return
      finished = true
      detach()
      if (waiting.delete(launch)) {
        resolve({ ok: false, aborted, queued: true })
        return
      }
      draining.add(id)
      controller.abort()
      resolve({ ok: false, aborted })
    }
    const onAbort = () => stop(true)
    const timer = setTimeout(() => stop(false), timeoutMs)
    caller?.addEventListener("abort", onAbort, { once: true })
    const complete = () => {
      if (finished) {
        draining.delete(id)
        dispatch()
        return false
      }
      finished = true
      detach()
      return true
    }
    const launch = () => {
      try {
        start(controller.signal).then(
          (value) => {
            if (complete()) resolve({ ok: true, value })
          },
          (error: unknown) => {
            if (complete()) reject(error)
          }
        )
      } catch (error) {
        if (complete()) reject(error)
      }
    }
    if (draining.size === 0) launch()
    else {
      waiting.add(launch)
      dispatch()
    }
  })
}
