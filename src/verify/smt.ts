// lemmascript-exempt(io-adapter): Standalone z3 -in SMT-LIB2 runner with strict timeout, orphan prevention, vacuity check, and receipts.
import { spawn, spawnSync, type ChildProcess } from "node:child_process"
import { accessSync, constants, existsSync } from "node:fs"
import { delimiter, join } from "node:path"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import type { VcCache } from "./cache"
import { checkSmtPreconditionsSatisfiable, checkSmtVacuity } from "./vacuity"

/** Options controlling `runZ3Smt2`. */
export interface SmtRunOptions {
  readonly logic?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly ruleId?: string
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly skipVacuityCheck?: boolean
  readonly rlimit?: number
}

/** Structured outcome returned by `runZ3Smt2`. */
export interface SmtRunResult {
  readonly status: "unsat" | "sat" | "unknown" | "timeout" | "unavailable"
  readonly model?: string
  readonly receipt?: EngineReceipt
  readonly reason?: string
  readonly cached?: boolean
  readonly durationMs: number
  readonly assertionCount: number
  readonly solverVersionTag: string
}

const activeChildren = new Set<ChildProcess>()
let cachedZ3Path: string | null | undefined
let cachedZ3Version: string | undefined
let exitHookRegistered = false

const killChildCleanly = (child: ChildProcess): void => {
  if (child.exitCode !== null || child.killed) return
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
  }, 250)
  forceTimer.unref?.()
}

const ensureExitHook = (): void => {
  if (exitHookRegistered) return
  exitHookRegistered = true
  process.once("exit", () => {
    for (const child of activeChildren) killChildCleanly(child)
  })
}

/** Return the number of currently active `z3` child processes (used for leak tests). */
export const getActiveSmtChildCount = (): number => activeChildren.size

const findExecutableOnPath = (name: string): string | undefined => {
  const pathEnv = process.env.PATH ?? ""
  const exts = process.platform === "win32" ? [".exe", ".cmd", ".bat", ""] : [""]
  for (const dir of pathEnv.split(delimiter)) {
    if (dir.length === 0) continue
    for (const ext of exts) {
      const candidate = join(dir, `${name}${ext}`)
      try {
        accessSync(candidate, constants.X_OK)
        return candidate
      } catch {
        // Continue scanning PATH.
      }
    }
  }
  return undefined
}

/** Resolve the `z3` executable path from explicit override, `Z3_PATH`, or `PATH` without spawning `which`. */
export const findZ3Binary = (explicit?: string): string | undefined => {
  if (explicit !== undefined && explicit.length > 0) return existsSync(explicit) ? explicit : undefined
  const envPath = process.env.Z3_PATH
  if (envPath !== undefined && envPath.length > 0 && existsSync(envPath)) return envPath
  if (cachedZ3Path !== undefined) return cachedZ3Path ?? undefined
  cachedZ3Path = findExecutableOnPath("z3") ?? null
  return cachedZ3Path ?? undefined
}

/** Return the installed `z3` version string, or `"unavailable"`. */
export const getZ3Version = (explicitPath?: string): string => {
  const bin = findZ3Binary(explicitPath)
  if (bin === undefined) return "unavailable"
  if (explicitPath === undefined && cachedZ3Version !== undefined) return cachedZ3Version
  const res = spawnSync(bin, ["--version"], { encoding: "utf8", timeout: 3000 })
  const version = res.status === 0 ? res.stdout.trim() : "unknown"
  if (explicitPath === undefined) cachedZ3Version = version
  return version
}

const extractModelBlock = (stdout: string): string | undefined => {
  const lines = stdout.split(/\r?\n/)
  const firstStatusIdx = lines.findIndex((l) => /^(?:sat|unsat|unknown|timeout)$/.test(l.trim()))
  const after =
    firstStatusIdx >= 0
      ? lines
          .slice(firstStatusIdx + 1)
          .join("\n")
          .trim()
      : ""
  if (after.length === 0) return undefined
  if (/\(error\b/.test(after) && !/\(model\b|\(define-fun\b/.test(after)) return undefined
  return after
}

const parseZ3Status = (stdout: string, timedOut: boolean): "unsat" | "sat" | "unknown" | "timeout" => {
  if (timedOut) return "timeout"
  const trimmed = stdout.trim()
  for (const rawLine of trimmed.split(/\r?\n/)) {
    const line = rawLine.trim()
    if (line === "unsat") return "unsat"
    if (line === "sat") return "sat"
    if (line === "timeout") return "timeout"
    if (line === "unknown") return "unknown"
  }
  if (/timeout/i.test(trimmed)) return "timeout"
  return "unknown"
}

const spawnZ3 = (
  bin: string,
  smt2: string,
  timeoutMs: number,
  seed: number,
  rlimit: number | undefined,
  signal: AbortSignal | undefined
): Promise<{ readonly stdout: string; readonly stderr: string; readonly timedOut: boolean; readonly aborted: boolean; readonly exitCode: number | null }> => {
  ensureExitHook()
  const timeoutSecs = Math.max(1, Math.ceil(timeoutMs / 1000))
  const args = ["-in", `-T:${timeoutSecs}`, `smt.random_seed=${seed}`]
  if (rlimit !== undefined && rlimit > 0) args.push(`rlimit=${Math.floor(rlimit)}`)
  return new Promise((resolve) => {
    let stdout = ""
    let stderr = ""
    let timedOut = false
    let aborted = false
    let settled = false
    const child = spawn(bin, args, { stdio: ["pipe", "pipe", "pipe"] })
    activeChildren.add(child)

    const finish = (code: number | null): void => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      signal?.removeEventListener("abort", onAbort)
      activeChildren.delete(child)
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
    if (!aborted) {
      child.stdin?.end(smt2, "utf8")
    }
  })
}

/**
 * Execute an SMT-LIB2 script via standalone `z3 -in` with strict timeout, vacuity rejection,
 * optional VC caching, zero orphan child processes, and unforgeable receipt minting.
 */
export const runZ3Smt2 = async (smt2: string, opts: SmtRunOptions = {}): Promise<SmtRunResult> => {
  const startedAt = Date.now()
  const logic = opts.logic ?? "QF_LRA"
  const timeoutMs = Math.max(10, opts.timeoutMs ?? 5000)
  const seed = opts.seed ?? 0
  const ruleId = opts.ruleId ?? "screenproof/smt"
  const queryDigest = computeDigest(smt2)
  const bin = findZ3Binary(opts.z3Path)
  if (bin === undefined) {
    return { status: "unavailable", reason: "z3 binary not found on PATH or Z3_PATH", durationMs: Date.now() - startedAt, assertionCount: 0, solverVersionTag: "unavailable" }
  }
  const solverVersionTag = getZ3Version(opts.z3Path)

  const vacuity = opts.skipVacuityCheck ? { vacuous: false, assertionCount: (smt2.match(/\(assert\b/g) ?? []).length, reasons: [] } : checkSmtVacuity(smt2)
  if (vacuity.vacuous) {
    return {
      status: "unknown",
      reason: `vacuous query rejected: ${vacuity.reasons.join("; ")}`,
      durationMs: Date.now() - startedAt,
      assertionCount: vacuity.assertionCount,
      solverVersionTag,
    }
  }

  const cacheKey = { solverVersionTag, logic, timeoutMs, seed, queryDigest }
  const cached = opts.cache?.get(cacheKey)
  if (cached !== undefined && cached.status !== "verified" && cached.status !== "proved") {
    const assertionCount = cached.assertionCount ?? vacuity.assertionCount
    const receipt = cached.status === "unsat" && assertionCount > 0 ? mintEngineReceipt({ ruleId, engine: "smt", status: "unsat", queryDigest, assertionCount }) : undefined
    return {
      status: cached.status,
      ...(cached.model !== undefined ? { model: cached.model } : {}),
      ...(cached.reason !== undefined ? { reason: cached.reason } : {}),
      ...(receipt !== undefined ? { receipt } : {}),
      cached: true,
      durationMs: Date.now() - startedAt,
      assertionCount,
      solverVersionTag,
    }
  }

  const normalizedQuery = smt2.includes("(check-sat") ? smt2 : `${smt2.trimEnd()}\n(check-sat)\n`
  const run = await spawnZ3(bin, normalizedQuery, timeoutMs, seed, opts.rlimit, opts.signal)
  const status = run.aborted ? "timeout" : parseZ3Status(run.stdout, run.timedOut)
  if (!opts.skipVacuityCheck && status === "unsat") {
    const precheck = await checkSmtPreconditionsSatisfiable(smt2, async (probe) => {
      if (opts.signal?.aborted) return "timeout"
      const probeRun = await spawnZ3(bin, probe, timeoutMs, seed, opts.rlimit, opts.signal)
      return probeRun.aborted ? "timeout" : parseZ3Status(probeRun.stdout, probeRun.timedOut)
    })
    if (precheck.vacuous) {
      const vacuityReason = `vacuous query rejected: ${precheck.reasons.join("; ")}`
      opts.cache?.set(cacheKey, {
        status: "unknown",
        reason: vacuityReason,
        assertionCount: vacuity.assertionCount,
        backend: "z3",
      })
      return {
        status: "unknown",
        reason: vacuityReason,
        cached: false,
        durationMs: Date.now() - startedAt,
        assertionCount: vacuity.assertionCount,
        solverVersionTag,
      }
    }
  }
  const model = status === "sat" ? extractModelBlock(run.stdout) : undefined
  const reason = run.aborted
    ? "z3 aborted by caller signal"
    : status === "timeout"
      ? `z3 exceeded timeout of ${timeoutMs}ms`
      : status === "unknown"
        ? (run.stderr.trim() || run.stdout.trim() || "z3 returned unknown").slice(0, 400)
        : undefined

  opts.cache?.set(cacheKey, {
    status,
    ...(model !== undefined ? { model } : {}),
    ...(reason !== undefined ? { reason } : {}),
    assertionCount: vacuity.assertionCount,
    backend: "z3",
  })

  const receipt =
    status === "unsat" && vacuity.assertionCount > 0
      ? mintEngineReceipt({ ruleId, engine: "smt", status: "unsat", queryDigest, assertionCount: vacuity.assertionCount })
      : undefined

  return {
    status,
    ...(model !== undefined ? { model } : {}),
    ...(reason !== undefined ? { reason } : {}),
    ...(receipt !== undefined ? { receipt } : {}),
    cached: false,
    durationMs: Date.now() - startedAt,
    assertionCount: vacuity.assertionCount,
    solverVersionTag,
  }
}
