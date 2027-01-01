// Persistent bounded z3 -in worker pool with sentinel framing, idle reaping, and crash/timeout recovery.
import { spawn, type ChildProcess } from "node:child_process"
import { cpus } from "node:os"

/** Raw result returned by executing a single SMT-LIB2 query against `z3`. */
export interface RawSmtExecResult {
  readonly stdout: string
  readonly stderr: string
  readonly timedOut: boolean
  readonly aborted: boolean
  readonly exitCode: number | null
}

interface PoolJob {
  readonly id: number
  readonly smt2: string
  readonly timeoutMs: number
  readonly seed: number
  readonly rlimit: number | undefined
  readonly signal: AbortSignal | undefined
  readonly resolve: (res: RawSmtExecResult) => void
  readonly onAbort: () => void
  readonly onTimeout: () => void
  timer: ReturnType<typeof setTimeout> | undefined
  settled: boolean
  started: boolean
}

interface PoolWorker {
  readonly pool: BinaryPool
  readonly child: ChildProcess
  stdout: string
  stderr: string
  current: PoolJob | undefined
  idleTimer: ReturnType<typeof setTimeout> | undefined
  dead: boolean
  closed: boolean
  closeWaiters: (() => void)[]
}

interface BinaryPool {
  readonly bin: string
  readonly workers: Set<PoolWorker>
  readonly queue: PoolJob[]
}

const MAX_POOL_SIZE = Math.min(4, Math.max(1, cpus().length))
const IDLE_REAP_MS = 2500
const KILL_GRACE_MS = 250
const CLOSE_WAIT_CAP_MS = 500

const pools = new Map<string, BinaryPool>()
const dyingChildren = new Set<ChildProcess>()
const oneShotChildren = new Set<ChildProcess>()
let nextJobId = 1
let exitHookRegistered = false

/** Terminate a child process cleanly with SIGTERM + grace SIGKILL, or immediate SIGKILL when `forceKill` is true. */
export const killChildCleanly = (child: ChildProcess, forceKill = false, graceMs = KILL_GRACE_MS): void => {
  if (child.exitCode !== null) return
  if (forceKill) {
    try {
      child.kill("SIGKILL")
    } catch {
      // Process already exited.
    }
    return
  }
  if (child.killed) return
  try {
    child.kill("SIGTERM")
  } catch {
    return
  }
  const forceTimer = setTimeout(() => {
    if (child.exitCode === null) {
      try {
        child.kill("SIGKILL")
      } catch {
        // Process already exited.
      }
    }
  }, graceMs)
  forceTimer.unref?.()
}

const waitForWorkerClose = (worker: PoolWorker): Promise<void> => {
  if (worker.closed || worker.child.exitCode !== null) return Promise.resolve()
  return new Promise((resolve) => {
    let done = false
    const finish = (): void => {
      if (done) return
      done = true
      clearTimeout(cap)
      resolve()
    }
    const cap = setTimeout(finish, CLOSE_WAIT_CAP_MS)
    cap.unref?.()
    worker.closeWaiters.push(finish)
  })
}

const clearIdleTimer = (worker: PoolWorker): void => {
  if (worker.idleTimer !== undefined) {
    clearTimeout(worker.idleTimer)
    worker.idleTimer = undefined
  }
}

const finalizeJob = (job: PoolJob, res: RawSmtExecResult): void => {
  if (job.settled) return
  job.settled = true
  if (job.timer !== undefined) {
    clearTimeout(job.timer)
    job.timer = undefined
  }
  job.signal?.removeEventListener("abort", job.onAbort)
  job.resolve(res)
}

const destroyWorker = (worker: PoolWorker, immediateKill: boolean, forceKill = false): Promise<void> => {
  if (worker.dead) return waitForWorkerClose(worker)
  worker.dead = true
  clearIdleTimer(worker)
  worker.pool.workers.delete(worker)
  if (!worker.closed && worker.child.exitCode === null) {
    dyingChildren.add(worker.child)
    if (immediateKill || forceKill) {
      killChildCleanly(worker.child, forceKill)
    } else {
      try {
        worker.child.stdin?.end()
      } catch {
        killChildCleanly(worker.child, false)
      }
      killChildCleanly(worker.child, false)
    }
  }
  return waitForWorkerClose(worker)
}

const removeFromQueue = (pool: BinaryPool, job: PoolJob): void => {
  const idx = pool.queue.indexOf(job)
  if (idx >= 0) pool.queue.splice(idx, 1)
}

const scheduleIdleReap = (worker: PoolWorker): void => {
  clearIdleTimer(worker)
  worker.idleTimer = setTimeout(() => {
    if (!worker.dead && worker.current === undefined) {
      void destroyWorker(worker, true)
    }
  }, IDLE_REAP_MS)
  worker.idleTimer.unref?.()
}

/** Normalize a solver random seed into an unsigned 32-bit integer. */
export const clampSeed = (seed: number): number => Math.max(0, Math.floor(Number.isFinite(seed) ? seed : 0)) >>> 0

const buildFramedScript = (job: PoolJob, marker: string): string => {
  const body = job.smt2.trimEnd()
  const rlimit = job.rlimit !== undefined && job.rlimit > 0 ? Math.floor(job.rlimit) : 0
  return `(reset)\n(set-option :model.v2 false)\n(set-option :model.compact true)\n(set-option :smt.mbqi true)\n(set-option :smt.case_split 1)\n(set-option :auto_config true)\n(set-option :smt.random_seed ${clampSeed(job.seed)})\n(set-option :rlimit ${rlimit})\n${body}\n(echo "${marker}")\n`
}

const findSentinel = (stdout: string, marker: string): { readonly index: number } | undefined => {
  const re = new RegExp(`(?:^|\\r?\\n)"?${marker}"?\\r?\\n`)
  const match = re.exec(stdout)
  if (match === null) return undefined
  return { index: match.index }
}

const finishWorkerJob = (worker: PoolWorker, job: PoolJob, rawStdout: string, timedOut: boolean, aborted: boolean, exitCode: number | null): void => {
  if (worker.current === job) worker.current = undefined
  const stderr = worker.stderr
  worker.stdout = ""
  worker.stderr = ""
  finalizeJob(job, { stdout: rawStdout, stderr, timedOut, aborted, exitCode })
  if (!worker.dead) {
    dispatch(worker.pool)
    if (worker.current === undefined) scheduleIdleReap(worker)
  } else {
    dispatch(worker.pool)
  }
}

const attachWorkerJob = (worker: PoolWorker, job: PoolJob): void => {
  clearIdleTimer(worker)
  worker.current = job
  worker.stdout = ""
  worker.stderr = ""
  job.started = true
  job.timer = setTimeout(job.onTimeout, Math.max(10, job.timeoutMs))
  job.timer.unref?.()
  const marker = `__SP_DONE_${job.id}__`
  const script = buildFramedScript(job, marker)
  try {
    const ok = worker.child.stdin?.write(script, "utf8")
    if (ok === undefined) {
      throw new Error("z3 stdin unavailable")
    }
  } catch {
    void destroyWorker(worker, true).then(() => {
      finishWorkerJob(worker, job, "", false, false, null)
    })
  }
}

const createWorker = (pool: BinaryPool): PoolWorker => {
  ensureExitHook()
  const child = spawn(pool.bin, ["-in"], { stdio: ["pipe", "pipe", "pipe"] })
  const worker: PoolWorker = {
    pool,
    child,
    stdout: "",
    stderr: "",
    current: undefined,
    idleTimer: undefined,
    dead: false,
    closed: false,
    closeWaiters: [],
  }
  pool.workers.add(worker)

  const handleClose = (code: number | null): void => {
    worker.closed = true
    worker.dead = true
    clearIdleTimer(worker)
    pool.workers.delete(worker)
    dyingChildren.delete(child)
    const waiters = worker.closeWaiters.splice(0)
    for (const w of waiters) w()
    const job = worker.current
    if (job !== undefined) {
      finishWorkerJob(worker, job, worker.stdout, false, false, code)
    } else {
      dispatch(pool)
    }
  }

  child.stdout?.setEncoding("utf8")
  child.stderr?.setEncoding("utf8")
  child.stdout?.on("data", (chunk: string) => {
    const job = worker.current
    if (job === undefined) return
    worker.stdout += chunk
    const marker = `__SP_DONE_${job.id}__`
    const hit = findSentinel(worker.stdout, marker)
    if (hit !== undefined) {
      const cleanStdout = worker.stdout.slice(0, hit.index)
      finishWorkerJob(worker, job, cleanStdout, false, false, null)
    }
  })
  child.stderr?.on("data", (chunk: string) => {
    if (worker.current !== undefined) worker.stderr += chunk
  })
  child.stdin?.on("error", () => {
    // Worker may close stdin early on crash/timeout/shutdown.
  })
  child.on("error", () => handleClose(null))
  child.on("close", (code) => handleClose(code))
  return worker
}

const dispatch = (pool: BinaryPool): void => {
  while (pool.queue.length > 0) {
    let idle: PoolWorker | undefined
    for (const w of pool.workers) {
      if (!w.dead && w.current === undefined) {
        idle = w
        break
      }
    }
    if (idle === undefined && pool.workers.size < MAX_POOL_SIZE) {
      idle = createWorker(pool)
    }
    if (idle === undefined) return
    const next = pool.queue.shift()
    if (next === undefined || next.settled) continue
    attachWorkerJob(idle, next)
  }
}

const getPool = (bin: string): BinaryPool => {
  let pool = pools.get(bin)
  if (pool === undefined) {
    pool = { bin, workers: new Set(), queue: [] }
    pools.set(bin, pool)
  }
  return pool
}

const hasExitCommand = (smt2: string): boolean => /\(\s*exit\b/.test(smt2)

import { basename } from "node:path"

const isBayleafSmtBin = (bin: string): boolean => /^(?:bayleaf(?:\.exe|\.mjs)?)$/i.test(basename(bin))

const runOneShotZ3 = (bin: string, smt2: string, timeoutMs: number, seed: number, rlimit: number | undefined, signal: AbortSignal | undefined): Promise<RawSmtExecResult> => {
  ensureExitHook()
  const isBayleaf = isBayleafSmtBin(bin)
  const isMjs = bin.endsWith(".mjs")
  const timeoutSecs = Math.max(1, Math.ceil(timeoutMs / 1000))
  const spawnCmd = isMjs ? process.execPath : bin
  const args = isBayleaf
    ? [
        ...(isMjs ? [bin] : []),
        "smt",
        "--stdin",
        "--timeout",
        String(Math.max(10, Math.floor(timeoutMs))),
        "--seed",
        String(clampSeed(seed)),
        ...(rlimit !== undefined && rlimit > 0 ? ["--rlimit", String(Math.floor(rlimit))] : []),
      ]
    : ["-in", `-T:${timeoutSecs}`, `smt.random_seed=${clampSeed(seed)}`, ...(rlimit !== undefined && rlimit > 0 ? [`rlimit=${Math.floor(rlimit)}`] : [])]
  return new Promise((resolve) => {
    let stdout = ""
    let stderr = ""
    let timedOut = false
    let aborted = false
    let settled = false
    const child = spawn(spawnCmd, args, { stdio: ["pipe", "pipe", "pipe"] })
    oneShotChildren.add(child)

    const finish = (code: number | null): void => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      signal?.removeEventListener("abort", onAbort)
      oneShotChildren.delete(child)
      resolve({ stdout, stderr, timedOut, aborted, exitCode: code })
    }
    const onAbort = (): void => {
      aborted = true
      killChildCleanly(child)
    }
    const timer = setTimeout(
      () => {
        timedOut = true
        killChildCleanly(child)
      },
      Math.max(10, timeoutMs)
    )
    timer.unref?.()

    if (signal?.aborted) onAbort()
    else signal?.addEventListener("abort", onAbort, { once: true })

    child.stdout?.setEncoding("utf8")
    child.stderr?.setEncoding("utf8")
    child.stdout?.on("data", (chunk: string) => {
      stdout += chunk
    })
    child.stderr?.on("data", (chunk: string) => {
      stderr += chunk
    })
    child.on("error", () => finish(null))
    child.on("close", (code) => finish(code))
    child.stdin?.on("error", () => {
      // Solver may exit before draining stdin on timeout/error.
    })
    if (!aborted) child.stdin?.end(smt2, "utf8")
  })
}

/** Kill all idle and busy pooled `z3` workers and cancel queued jobs immediately. */
export const shutdownSmtPool = (forceKill = false): void => {
  for (const pool of pools.values()) {
    const queued = pool.queue.splice(0)
    for (const job of queued) finalizeJob(job, { stdout: "", stderr: "", timedOut: false, aborted: true, exitCode: null })
    for (const worker of [...pool.workers]) {
      const active = worker.current
      worker.current = undefined
      void destroyWorker(worker, true, forceKill)
      if (active !== undefined) finalizeJob(active, { stdout: worker.stdout, stderr: worker.stderr, timedOut: false, aborted: true, exitCode: null })
    }
  }
  pools.clear()
  for (const child of oneShotChildren) killChildCleanly(child, forceKill)
}

const ensureExitHook = (): void => {
  if (exitHookRegistered) return
  exitHookRegistered = true
  process.once("exit", () => shutdownSmtPool(true))
}

/**
 * Return the number of currently active (busy, dying, or one-shot) `z3` child processes.
 * Idle pooled workers waiting for reuse within their unref'd grace period are excluded.
 */
export const getActiveSmtChildCount = (): number => {
  let count = dyingChildren.size + oneShotChildren.size
  for (const pool of pools.values()) {
    for (const worker of pool.workers) {
      if (worker.current !== undefined) count += 1
    }
  }
  return count
}

/** Execute an SMT-LIB2 script via the persistent pooled `z3 -in` worker pool (or one-shot if it contains `(exit)`). */
export const executeZ3Pooled = (
  bin: string,
  smt2: string,
  timeoutMs: number,
  seed: number,
  rlimit: number | undefined,
  signal: AbortSignal | undefined
): Promise<RawSmtExecResult> => {
  if (signal?.aborted) {
    return Promise.resolve({ stdout: "", stderr: "", timedOut: false, aborted: true, exitCode: null })
  }
  if (hasExitCommand(smt2) || isBayleafSmtBin(bin)) {
    return runOneShotZ3(bin, smt2, timeoutMs, seed, rlimit, signal)
  }
  ensureExitHook()
  const pool = getPool(bin)

  return new Promise((resolve) => {
    const cancelJob = (timedOut: boolean, aborted: boolean): void => {
      if (job.settled) return
      if (!job.started) {
        removeFromQueue(pool, job)
        finalizeJob(job, { stdout: "", stderr: "", timedOut, aborted, exitCode: null })
        return
      }
      let owner: PoolWorker | undefined
      for (const w of pool.workers) {
        if (w.current === job) {
          owner = w
          break
        }
      }
      if (owner === undefined) {
        finalizeJob(job, { stdout: "", stderr: "", timedOut, aborted, exitCode: null })
        return
      }
      owner.current = undefined
      const partialOut = owner.stdout
      const partialErr = owner.stderr
      owner.stdout = ""
      owner.stderr = ""
      void destroyWorker(owner, true).then(() => {
        dispatch(pool)
        finalizeJob(job, { stdout: partialOut, stderr: partialErr, timedOut, aborted, exitCode: null })
      })
    }

    const job: PoolJob = {
      id: nextJobId++,
      smt2,
      timeoutMs,
      seed,
      rlimit,
      signal,
      resolve,
      onAbort: () => cancelJob(false, true),
      onTimeout: () => cancelJob(true, false),
      timer: undefined,
      settled: false,
      started: false,
    }

    signal?.addEventListener("abort", job.onAbort, { once: true })

    pool.queue.push(job)
    dispatch(pool)
  })
}
