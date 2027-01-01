// Standalone z3 -in SMT-LIB2 runner with strict timeout, orphan prevention, vacuity check, and receipts.
import { spawnSync } from "node:child_process"
import { accessSync, constants, readFileSync } from "node:fs"
import { createRequire } from "node:module"
import { homedir } from "node:os"
import { basename, delimiter, dirname, join, resolve } from "node:path"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import { canUseBayleafNodeForSmt, getBayleafNodeZ3VersionTag, isBayleafNodeReadySync, prepareBayleafNode, runNodeSmt2 } from "./bayleaf-node"
import { computeVcCacheKey, type VcCache } from "./cache"
import { parseSmtScript } from "./smt-forms"
import { clampSeed, executeZ3Pooled, getActiveSmtChildCount as activeCount, shutdownSmtPool as shutdown } from "./smt-pool"
import { DEFAULT_SOLVER_TIMEOUT_MS } from "./timeouts"
import { checkSmtPreconditionsSatisfiable, checkSmtVacuity } from "./vacuity"

// Keep Node child-process types out of portable declaration graphs.
export const getActiveSmtChildCount: () => number = activeCount
export const shutdownSmtPool: (forceKill?: boolean) => void = shutdown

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

let cachedZ3Path: string | null | undefined
const z3Versions = new Map<string, string>()
const MAX_PROBE_MEMO = 512
const probeMemo = new Map<string, "sat" | "unsat" | "unknown" | "timeout" | "unavailable">()
const inFlightQueries = new Map<string, { readonly signal: AbortSignal | undefined; readonly promise: Promise<SmtRunResult> }>()

const SHIM_DIR_RE = /[\\/]mise[\\/]shims(?:[\\/]|$)/i
const COMMON_REAL_Z3_PATHS = ["/opt/homebrew/bin/z3", "/usr/local/bin/z3", "/usr/bin/z3"]

/** Return true when `candidate` exists and is executable by the current user. */
export const isExecutable = (candidate: string): boolean => {
  try {
    accessSync(candidate, constants.X_OK)
    return true
  } catch {
    return false
  }
}

/** Locate an executable on `PATH`, optionally skipping mise shim directories. */
export const findExecutableOnPath = (name: string, skipShims = false): string | undefined => {
  const pathEnv = process.env.PATH ?? ""
  const exts = process.platform === "win32" ? [".exe", ".cmd", ".bat", ""] : [""]
  for (const dir of pathEnv.split(delimiter)) {
    if (dir.length === 0) continue
    if (skipShims && SHIM_DIR_RE.test(dir)) continue
    for (const ext of exts) {
      const candidate = join(dir, `${name}${ext}`)
      if (isExecutable(candidate)) return candidate
    }
  }
  return undefined
}

const resolveMiseWhichZ3 = (): string | undefined => {
  const res = spawnSync("mise", ["which", "z3"], { encoding: "utf8", timeout: 2000 })
  if (res.status !== 0) return undefined
  const hit = res.stdout.trim()
  return hit.length > 0 && isExecutable(hit) ? hit : undefined
}

const BAYLEAF_TARGETS: Readonly<Record<string, string>> = {
  "darwin-arm64": "aarch64-apple-darwin",
  "darwin-x64": "x86_64-apple-darwin",
  "linux-x64": "x86_64-unknown-linux-gnu",
  "linux-arm64": "aarch64-unknown-linux-gnu",
}

const isBayleafSmtBinary = (bin: string): boolean => /^bayleaf(?:\.exe|\.mjs)?$/i.test(basename(bin))

const isRunnableBayleafSmt = (candidate: string): boolean => {
  if (!isExecutable(candidate)) return false
  const res = candidate.endsWith(".mjs")
    ? spawnSync(process.execPath, [candidate, "smt", "--version"], { encoding: "utf8", timeout: 3000 })
    : spawnSync(candidate, ["smt", "--version"], { encoding: "utf8", timeout: 3000 })
  return res.status === 0
}

const findBayleafSmtCandidate = (): string | undefined => {
  const envBayleaf = process.env.BAYLEAF_PATH
  if (envBayleaf !== undefined && envBayleaf.length > 0) return isRunnableBayleafSmt(envBayleaf) ? envBayleaf : undefined
  try {
    const req = createRequire(import.meta.url)
    const pkgPath = resolve(dirname(req.resolve("@ontoapp/bayleaf/node")), "..", "package.json")
    const pkg = JSON.parse(readFileSync(pkgPath, "utf8")) as { readonly version?: string }
    const target = BAYLEAF_TARGETS[`${process.platform}-${process.arch}`]
    if (typeof pkg.version === "string" && target !== undefined) {
      const root = process.env.BAYLEAF_CACHE_DIR?.trim()
        ? resolve(process.env.BAYLEAF_CACHE_DIR.trim())
        : join(process.env.XDG_CACHE_HOME?.trim() || join(homedir(), ".cache"), "bayleaf")
      const cached = join(root, `v${pkg.version}`, target, "bayleaf")
      if (isRunnableBayleafSmt(cached)) return cached
    }
    const onPath = findExecutableOnPath("bayleaf", false)
    if (onPath !== undefined && isRunnableBayleafSmt(onPath)) return onPath
    if (process.env.BAYLEAF_MODE !== "wasm") {
      const wrapper = join(dirname(pkgPath), "bin", "bayleaf.mjs")
      if (isRunnableBayleafSmt(wrapper)) return wrapper
    }
  } catch {
    const onPath = findExecutableOnPath("bayleaf", false)
    if (onPath !== undefined && isRunnableBayleafSmt(onPath)) return onPath
  }
  return undefined
}

const isRunnableZ3 = (candidate: string): boolean => {
  if (!isExecutable(candidate)) return false
  if (isBayleafSmtBinary(candidate)) return isRunnableBayleafSmt(candidate)
  const res = spawnSync(candidate, ["--version"], { encoding: "utf8", timeout: 2000 })
  return res.status === 0
}

/** Resolve the SMT solver executable: explicit override, `Z3_PATH`, bundled `bayleaf smt`, or system `z3`. */
export const findZ3Binary = (explicit?: string): string | undefined => {
  if (explicit !== undefined && explicit.length > 0) return isRunnableZ3(explicit) ? explicit : undefined
  const envPath = process.env.Z3_PATH
  if (envPath !== undefined && envPath.length > 0) return isRunnableZ3(envPath) ? envPath : undefined
  if (cachedZ3Path !== undefined) return cachedZ3Path ?? undefined
  const bayleafSmt = findBayleafSmtCandidate()
  if (bayleafSmt !== undefined) {
    cachedZ3Path = bayleafSmt
    return bayleafSmt
  }
  const realOnPath = findExecutableOnPath("z3", true)
  const shimOnPath = realOnPath === undefined ? findExecutableOnPath("z3", false) : undefined
  const onPath = realOnPath !== undefined && isRunnableZ3(realOnPath) ? realOnPath : shimOnPath !== undefined && isRunnableZ3(shimOnPath) ? shimOnPath : undefined
  const commonReal = onPath === undefined ? COMMON_REAL_Z3_PATHS.find(isRunnableZ3) : undefined
  const resolved = onPath ?? commonReal ?? resolveMiseWhichZ3()
  cachedZ3Path = resolved ?? null
  return cachedZ3Path ?? undefined
}

/** Return the installed SMT solver version string (in-process `@ontoapp/bayleaf/node`, `bayleaf smt --version`, or `z3 --version`), or `"unavailable"`. */
export const getZ3Version = (explicitPath?: string): string => {
  if ((explicitPath === undefined || explicitPath.length === 0) && !(process.env.Z3_PATH && process.env.Z3_PATH.length > 0) && isBayleafNodeReadySync()) {
    const nodeTag = getBayleafNodeZ3VersionTag()
    if (nodeTag !== undefined) return nodeTag
  }
  const bin = findZ3Binary(explicitPath)
  if (bin === undefined) return "unavailable"
  const known = z3Versions.get(bin)
  if (known !== undefined) return known
  const args = isBayleafSmtBinary(bin) ? ["smt", "--version"] : ["--version"]
  const res = bin.endsWith(".mjs") ? spawnSync(process.execPath, [bin, ...args], { encoding: "utf8", timeout: 3000 }) : spawnSync(bin, args, { encoding: "utf8", timeout: 3000 })
  const version = res.status === 0 ? res.stdout.trim() : "unknown"
  if (res.status === 0) z3Versions.set(bin, version)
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

/** Parse the primary Z3 status line while rejecting queries that emitted `(error ...)` before status. */
export const parseZ3Status = (stdout: string, timedOut: boolean): "unsat" | "sat" | "unknown" | "timeout" => {
  if (timedOut) return "timeout"
  const trimmed = stdout.trim()
  let sawError = false
  for (const rawLine of trimmed.split(/\r?\n/)) {
    const line = rawLine.trim()
    if (/^\(error\b/.test(line)) {
      sawError = true
      continue
    }
    if (line === "unsat") return sawError ? "unknown" : "unsat"
    if (line === "sat") return sawError ? "unknown" : "sat"
    if (line === "timeout") return "timeout"
    if (line === "unknown") return "unknown"
  }
  if (!sawError && /timeout/i.test(trimmed)) return "timeout"
  return "unknown"
}

const rememberProbe = (key: string, status: "sat" | "unsat" | "unknown" | "timeout" | "unavailable"): void => {
  if (status !== "sat" && status !== "unsat") return
  if (probeMemo.has(key)) probeMemo.delete(key)
  probeMemo.set(key, status)
  if (probeMemo.size > MAX_PROBE_MEMO) {
    const oldest = probeMemo.keys().next()
    if (!oldest.done) probeMemo.delete(oldest.value)
  }
}

/**
 * Execute an SMT-LIB2 script via the persistent pooled `z3 -in` runner with strict timeout,
 * vacuity rejection, probe memoization, optional VC caching, zero orphan child processes, and receipt minting.
 */
export const runZ3Smt2 = async (smt2: string, opts: SmtRunOptions = {}): Promise<SmtRunResult> => {
  const startedAt = Date.now()
  const aborted = (): SmtRunResult => ({
    status: "timeout",
    reason: "z3 aborted by caller signal",
    durationMs: Date.now() - startedAt,
    assertionCount: 0,
    solverVersionTag: "cancelled",
  })
  if (opts.signal?.aborted) return aborted()
  const logic = opts.logic ?? "QF_LRA"
  const timeoutMs = Math.max(10, opts.timeoutMs ?? DEFAULT_SOLVER_TIMEOUT_MS)
  const seed = clampSeed(opts.seed ?? 0)
  const ruleId = opts.ruleId ?? "screenproof/smt"
  const queryDigest = computeDigest(smt2)
  const script = parseSmtScript(smt2)
  const vacuity = opts.skipVacuityCheck ? { vacuous: false, assertionCount: script.forms.filter((f) => f.head === "assert").length, reasons: [] } : checkSmtVacuity(smt2, script)
  if (vacuity.vacuous) {
    return {
      status: "unknown",
      reason: `vacuous query rejected: ${vacuity.reasons.join("; ")}`,
      durationMs: Date.now() - startedAt,
      assertionCount: vacuity.assertionCount,
      solverVersionTag: "vacuity-guard",
    }
  }

  const nodeEligible = canUseBayleafNodeForSmt(opts) && (await prepareBayleafNode(opts.signal))
  if (opts.signal?.aborted) return aborted()
  const nodeTag = nodeEligible ? getBayleafNodeZ3VersionTag() : undefined
  const bin = nodeTag !== undefined ? undefined : findZ3Binary(opts.z3Path)
  if (!nodeEligible && bin === undefined) {
    return { status: "unavailable", reason: "z3 binary not found on PATH or Z3_PATH", durationMs: Date.now() - startedAt, assertionCount: 0, solverVersionTag: "unavailable" }
  }
  const solverVersionTag = nodeTag ?? (bin !== undefined ? getZ3Version(opts.z3Path) : undefined)

  const rlimit = opts.rlimit !== undefined && opts.rlimit > 0 ? Math.floor(opts.rlimit) : 0
  const skipVacuityCheck = opts.skipVacuityCheck === true
  const baseCacheKey = { logic, timeoutMs, seed, queryDigest, rlimit, skipVacuityCheck }
  const evidence = (status: SmtRunResult["status"], assertionCount: number): EngineReceipt | undefined => {
    if (skipVacuityCheck || (status !== "unsat" && status !== "sat") || assertionCount !== vacuity.assertionCount || assertionCount <= 0) return undefined
    return mintEngineReceipt({ ruleId, engine: "smt", status, queryDigest, assertionCount })
  }
  const cacheKey = solverVersionTag !== undefined ? { solverVersionTag, ...baseCacheKey } : undefined
  const cached = cacheKey !== undefined ? opts.cache?.get(cacheKey) : undefined
  if (cached !== undefined && (cached.status === "sat" || cached.status === "unsat") && cached.assertionCount === vacuity.assertionCount) {
    const assertionCount = cached.assertionCount
    const receipt = evidence(cached.status, assertionCount)
    return {
      status: cached.status,
      ...(cached.model !== undefined ? { model: cached.model } : {}),
      ...(cached.reason !== undefined ? { reason: cached.reason } : {}),
      ...(receipt !== undefined ? { receipt } : {}),
      cached: true,
      durationMs: Date.now() - startedAt,
      assertionCount,
      solverVersionTag: solverVersionTag!,
    }
  }

  const inFlightKey =
    cacheKey !== undefined
      ? `${nodeTag !== undefined ? "bayleaf-node" : (bin ?? "")}\0${computeVcCacheKey(cacheKey)}`
      : `bayleaf-node-cold\0${computeVcCacheKey({ solverVersionTag: "bayleaf-node-cold", ...baseCacheKey })}`
  const existing = inFlightQueries.get(inFlightKey)
  if (existing !== undefined && existing.signal === opts.signal) {
    const shared = await existing.promise
    if (opts.signal?.aborted) return aborted()
    const receipt = evidence(shared.status, shared.assertionCount)
    return {
      ...shared,
      ...(receipt !== undefined ? { receipt } : {}),
      cached: true,
      durationMs: Date.now() - startedAt,
    }
  }

  const execute = async (): Promise<SmtRunResult> => {
    const normalizedQuery = script.checked ? smt2 : `${smt2.trimEnd()}\n(check-sat)\n`
    const nodeRes = nodeEligible ? await runNodeSmt2(normalizedQuery, opts) : undefined
    if (nodeRes !== undefined) {
      const status = nodeRes.status
      const effectiveTag = nodeRes.solverVersionTag || solverVersionTag || "bayleaf-node-z3"
      const writeKey = { solverVersionTag: effectiveTag, ...baseCacheKey }
      if (opts.signal?.aborted) return aborted()
      if (!skipVacuityCheck && status === "unsat") {
        const precheck = await checkSmtPreconditionsSatisfiable(smt2, async (probe) => {
          if (opts.signal?.aborted) return "timeout"
          const probeKey = `bayleaf-node\0${effectiveTag}\0${seed}\0${rlimit}\0${computeDigest(probe)}`
          const memo = probeMemo.get(probeKey)
          if (memo !== undefined) return memo
          const probeRes = await runNodeSmt2(probe, opts)
          if (probeRes === undefined) return "unavailable"
          rememberProbe(probeKey, probeRes.status)
          return probeRes.status
        })
        if (opts.signal?.aborted) return aborted()
        if (precheck.vacuous || precheck.inconclusive) {
          const reason = (precheck.vacuous ? "vacuous query rejected: " : "") + precheck.reasons.join("; ")
          return {
            status: precheck.inconclusive ?? "unknown",
            reason,
            cached: false,
            durationMs: Date.now() - startedAt,
            assertionCount: vacuity.assertionCount,
            solverVersionTag: effectiveTag,
          }
        }
      }
      const model = status === "sat" ? nodeRes.model : undefined
      const reason = nodeRes.reason
      opts.cache?.set(writeKey, {
        status,
        ...(model !== undefined ? { model } : {}),
        ...(reason !== undefined ? { reason } : {}),
        assertionCount: vacuity.assertionCount,
        backend: "bayleaf-node",
      })
      const receipt = evidence(status, vacuity.assertionCount)
      return {
        status,
        ...(model !== undefined ? { model } : {}),
        ...(reason !== undefined ? { reason } : {}),
        ...(receipt !== undefined ? { receipt } : {}),
        cached: false,
        durationMs: Date.now() - startedAt,
        assertionCount: vacuity.assertionCount,
        solverVersionTag: effectiveTag,
      }
    }
    const fallbackBin = bin ?? findZ3Binary(opts.z3Path)
    if (fallbackBin === undefined) {
      return { status: "unavailable", reason: "z3 binary not found on PATH or Z3_PATH", durationMs: Date.now() - startedAt, assertionCount: 0, solverVersionTag: "unavailable" }
    }
    const fallbackTag = getZ3Version(fallbackBin)
    const fallbackWriteKey = { solverVersionTag: fallbackTag, ...baseCacheKey }
    const run = await executeZ3Pooled(fallbackBin, normalizedQuery, timeoutMs, seed, opts.rlimit, opts.signal)
    const status = run.aborted ? "timeout" : parseZ3Status(run.stdout, run.timedOut)
    if (opts.signal?.aborted) return aborted()
    if (!skipVacuityCheck && status === "unsat") {
      const precheck = await checkSmtPreconditionsSatisfiable(smt2, async (probe) => {
        if (opts.signal?.aborted) return "timeout"
        const probeKey = `${fallbackBin}\0${fallbackTag}\0${seed}\0${rlimit}\0${computeDigest(probe)}`
        const memo = probeMemo.get(probeKey)
        if (memo !== undefined) return memo
        const probeRun = await executeZ3Pooled(fallbackBin, probe, timeoutMs, seed, opts.rlimit, opts.signal)
        const probeStatus = probeRun.aborted ? "timeout" : parseZ3Status(probeRun.stdout, probeRun.timedOut)
        rememberProbe(probeKey, probeStatus)
        return probeStatus
      })
      if (opts.signal?.aborted) return aborted()
      if (precheck.vacuous || precheck.inconclusive) {
        const reason = (precheck.vacuous ? "vacuous query rejected: " : "") + precheck.reasons.join("; ")
        return {
          status: precheck.inconclusive ?? "unknown",
          reason,
          cached: false,
          durationMs: Date.now() - startedAt,
          assertionCount: vacuity.assertionCount,
          solverVersionTag: fallbackTag,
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

    opts.cache?.set(fallbackWriteKey, {
      status,
      ...(model !== undefined ? { model } : {}),
      ...(reason !== undefined ? { reason } : {}),
      assertionCount: vacuity.assertionCount,
      backend: "z3",
    })

    const receipt = evidence(status, vacuity.assertionCount)
    return {
      status,
      ...(model !== undefined ? { model } : {}),
      ...(reason !== undefined ? { reason } : {}),
      ...(receipt !== undefined ? { receipt } : {}),
      cached: false,
      durationMs: Date.now() - startedAt,
      assertionCount: vacuity.assertionCount,
      solverVersionTag: fallbackTag,
    }
  }

  const promise = execute()
  inFlightQueries.set(inFlightKey, { signal: opts.signal, promise })
  try {
    const result = await promise
    return opts.signal?.aborted ? aborted() : result
  } finally {
    if (inFlightQueries.get(inFlightKey)?.promise === promise) inFlightQueries.delete(inFlightKey)
  }
}
