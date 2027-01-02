// In-process Node/Bun N-API v8 adapter for @ontoapp/bayleaf/node (zero shell-outs).
import { existsSync, readFileSync } from "node:fs"
import { createRequire } from "node:module"
import { resolve } from "node:path"
import { pathToFileURL } from "node:url"
import type { BayleafMemberOutcome, BayleafRunOptions, BayleafRunResult } from "./bayleaf"
import type { SmtRunOptions } from "./smt"
import { filterMembersByPrefixes, solverSelection } from "./bayleaf-selection"
import { runNativeTask } from "./native-task"
import { DEFAULT_SOLVER_TIMEOUT_MS } from "./timeouts"

interface NodeBayleafMember {
  readonly name: string
  readonly kind: string
  readonly outcome: BayleafMemberOutcome["outcome"]
  readonly counterexample?: { readonly raw: string } | null
  readonly assertions?: readonly { readonly failed: boolean; readonly message: string }[]
}

interface NodeVerifyDafnyResult {
  readonly ok: boolean
  readonly status: "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive" | "Error"
  readonly members: readonly NodeBayleafMember[]
  readonly counterexample: string | null
  readonly reason: string | null
  readonly assertionCount: number
  readonly durationMs: number
  readonly solverVersion: string
}

interface NodeSolveSmt2Result {
  readonly status: "sat" | "unsat" | "unknown" | "error"
  readonly model: string | null
  readonly reason: string | null
  readonly durationMs: number
  readonly solverVersion: string
}

interface BayleafNodeModule {
  readonly isNativeAddonAvailable: () => boolean
  readonly verifyDafny: (source: string, opts?: Record<string, unknown>) => Promise<NodeVerifyDafnyResult>
  readonly solveSmt2: (smt2: string, opts?: Record<string, unknown>) => Promise<NodeSolveSmt2Result>
  readonly z3Version: () => string
  readonly bayleafVersion: () => string
}

export interface NodeSmt2Outcome {
  readonly status: "unsat" | "sat" | "unknown" | "timeout"
  readonly model?: string
  readonly reason?: string
  readonly solverVersionTag: string
}

let cachedMod: BayleafNodeModule | null | undefined
let cachedModPromise: Promise<BayleafNodeModule | undefined> | undefined

const isAddonOverrideMissing = (): boolean => {
  const override = process.env.BAYLEAF_NATIVE_ADDON_PATH?.trim()
  return Boolean(override && !existsSync(resolve(override)))
}

const isBayleafNodeEnvDisabled = (): boolean => process.env.BAYLEAF_MODE === "wasm"

// bayleafVersion() identifies the binary, not the JS wrapper which forwards
// cancellation. Overriding only the binary leaves the installed wrapper in use.
const deadlineReason = (engine: string, timeoutMs: number, queued: boolean | undefined): string => {
  const reason = `${engine} exceeded timeout of ${timeoutMs}ms${queued ? " waiting for a cancelled native worker to stop" : ""}`
  if (!process.env.BAYLEAF_NATIVE_ADDON_PATH?.trim()) return reason
  try {
    const entry = createRequire(import.meta.url).resolve("@ontoapp/bayleaf/node")
    const pkg = JSON.parse(readFileSync(resolve(entry, "../../package.json"), "utf8")) as { version?: unknown }
    const native = cachedMod?.bayleafVersion().split(" ")[0]
    if (native && typeof pkg.version === "string" && pkg.version !== native) {
      return `${reason}. @ontoapp/bayleaf ${pkg.version} and native addon ${native} differ. The worker may still be running. Install the matching package or unset BAYLEAF_NATIVE_ADDON_PATH.`
    }
  } catch {
    // Package metadata may be absent from a bundle.
  }
  return reason
}

/** Return true when `@ontoapp/bayleaf/node` may serve a Dafny verification call without violating explicit overrides. */
export const canUseBayleafNodeForDafny = (opts: BayleafRunOptions): boolean => {
  if (isBayleafNodeEnvDisabled() || isAddonOverrideMissing()) return false
  if (opts.backend === "wasm") return false
  if (opts.bayleafPath !== undefined && opts.bayleafPath.length > 0) return false
  if (process.env.BAYLEAF_PATH !== undefined && process.env.BAYLEAF_PATH.length > 0) return false
  return true
}

/** Return true when `@ontoapp/bayleaf/node` may serve an SMT-LIB2 call without violating explicit overrides. */
export const canUseBayleafNodeForSmt = (opts: SmtRunOptions): boolean => {
  if (isBayleafNodeEnvDisabled() || isAddonOverrideMissing()) return false
  if (opts.z3Path !== undefined && opts.z3Path.length > 0) return false
  if (process.env.Z3_PATH !== undefined && process.env.Z3_PATH.length > 0) return false
  return true
}

const importBayleafNode = async (): Promise<BayleafNodeModule | undefined> => {
  try {
    const req = createRequire(import.meta.url)
    const entry = req.resolve("@ontoapp/bayleaf/node")
    const mod = (await import(pathToFileURL(entry).href)) as Partial<BayleafNodeModule>
    if (
      typeof mod.isNativeAddonAvailable !== "function" ||
      typeof mod.verifyDafny !== "function" ||
      typeof mod.solveSmt2 !== "function" ||
      typeof mod.z3Version !== "function" ||
      typeof mod.bayleafVersion !== "function"
    ) {
      cachedMod = null
      return undefined
    }
    cachedMod = mod as BayleafNodeModule
    return cachedMod
  } catch {
    cachedMod = null
    return undefined
  }
}

/** Load `@ontoapp/bayleaf/node` dynamically and memoize the module handle (undefined when absent). */
export const loadBayleafNode = async (): Promise<BayleafNodeModule | undefined> => {
  if (cachedMod !== undefined) return cachedMod ?? undefined
  if (cachedModPromise === undefined) {
    cachedModPromise = importBayleafNode().finally(() => {
      cachedModPromise = undefined
    })
  }
  return cachedModPromise
}

/** Return true when the `@ontoapp/bayleaf/node` module is already loaded and its native addon exists locally. */
export const isBayleafNodeReadySync = (): boolean => {
  if (isBayleafNodeEnvDisabled() || isAddonOverrideMissing() || cachedMod === null || cachedMod === undefined) return false
  try {
    return cachedMod.isNativeAddonAvailable()
  } catch {
    return false
  }
}

/** Return a Bayleaf version tag only when the native addon is loaded and available. */
export const getBayleafNodeVersionTag = (): string | undefined => {
  if (isBayleafNodeEnvDisabled() || isAddonOverrideMissing()) return undefined
  if (cachedMod !== null && cachedMod !== undefined) {
    try {
      if (cachedMod.isNativeAddonAvailable()) return `bayleaf-node-${cachedMod.bayleafVersion()}+z3-${cachedMod.z3Version()}`
    } catch {
      return undefined
    }
  }
  return undefined
}

/** Return a Z3 version tag only when the native addon is loaded and available. */
export const getBayleafNodeZ3VersionTag = (): string | undefined => {
  if (isBayleafNodeEnvDisabled() || isAddonOverrideMissing()) return undefined
  if (cachedMod !== null && cachedMod !== undefined) {
    try {
      if (cachedMod.isNativeAddonAvailable()) return cachedMod.z3Version()
    } catch {
      return undefined
    }
  }
  return undefined
}

/** Probe whether `@ontoapp/bayleaf/node` is importable and its native addon is currently cached locally. */
export const probeBayleafNodeStatus = async (): Promise<{ readonly available: boolean; readonly bayleafVersion?: string; readonly z3Version?: string }> => {
  if (isBayleafNodeEnvDisabled() || isAddonOverrideMissing()) return { available: false }
  const mod = await loadBayleafNode()
  if (mod === undefined) return { available: false }
  try {
    if (!mod.isNativeAddonAvailable()) return { available: false }
    return { available: true, bayleafVersion: mod.bayleafVersion(), z3Version: mod.z3Version() }
  } catch {
    return { available: false }
  }
}

// Only the package can initialize a cold N-API addon. Share one bootstrap across
// competing proof requests so they do not download and unpack the same archive.
// This is a health check only. It never mints receipts or enters a VC cache.
let bootstrap: Promise<boolean> | undefined
let lastFailure = 0
export const prepareBayleafNode = async (signal?: AbortSignal): Promise<boolean> => {
  if (signal?.aborted || isBayleafNodeEnvDisabled() || isAddonOverrideMissing()) return false
  const mod = await loadBayleafNode()
  if (!mod || signal?.aborted) return false
  if (getBayleafNodeZ3VersionTag() !== undefined && getBayleafNodeVersionTag() !== undefined) return true
  if (process.env.BAYLEAF_NO_DOWNLOAD === "1" || Date.now() - lastFailure < 30000) return false
  if (!bootstrap) {
    bootstrap = mod
      .solveSmt2("(set-logic QF_LIA)\n(declare-const n Int)\n(assert (= n 1))\n(check-sat)\n", { timeoutMs: 1000 })
      .then((result) => result.status === "sat" && getBayleafNodeZ3VersionTag() !== undefined && getBayleafNodeVersionTag() !== undefined)
      .catch(() => false)
      .then((ok) => {
        if (!ok) lastFailure = Date.now()
        return ok
      })
      .finally(() => {
        bootstrap = undefined
      })
  }
  if (!signal) return bootstrap
  const work = bootstrap
  const raced = await runNativeTask(() => work, 35000, signal)
  return raced.ok && raced.value
}

let arithmeticCapability: Promise<boolean> | undefined

// Older addons silently ignored unknown options. Check that the binary's
// request parser actually recognizes the option before relying on it.
export const supportsBayleafNodeArithmetic = async (signal?: AbortSignal): Promise<boolean> => {
  if (signal?.aborted) return false
  const mod = await loadBayleafNode()
  if (!mod) return false
  arithmeticCapability ??= runNativeTask(
    (probeSignal) => mod.verifyDafny("lemma SpSolverOption() ensures true {}", { arithmeticSolver: "invalid", timeoutSecs: 2, signal: probeSignal }),
    2500,
    undefined
  )
    .then((probe) => probe.ok && probe.value.status === "Error" && !!probe.value.reason?.includes("arithmeticSolver"))
    .catch(() => false)
  return arithmeticCapability
}

let utf16Capability: Promise<boolean> | undefined

/** Check the addon behavior before sending a user VC in UTF-16 mode. */
export const supportsBayleafNodeUtf16 = async (signal?: AbortSignal): Promise<boolean> => {
  if (signal?.aborted) return false
  const mod = await loadBayleafNode()
  if (mod === undefined) return false
  utf16Capability ??= runNativeTask(
    (probeSignal) => mod.verifyDafny('lemma SpUtf16Mode() ensures |"😀"| == 2 {}', { unicodeChar: false, timeoutSecs: 2, signal: probeSignal }),
    2500,
    undefined
  )
    .then((probe) => probe.ok && probe.value.status === "Correct" && probe.value.members.some((m) => m.outcome === "Correct"))
    .catch(() => false)
  return utf16Capability
}

const mapDafnyStatus = (status: NodeVerifyDafnyResult["status"]): BayleafRunResult["status"] => {
  if (status === "Correct") return "verified"
  if (status === "Errors") return "sat"
  if (status === "TimedOut" || status === "OutOfResource") return "timeout"
  return "unknown"
}

const mapMembers = (members: readonly NodeBayleafMember[]): BayleafMemberOutcome[] =>
  members.map((m) => ({
    name: m.name,
    kind: m.kind,
    outcome: m.outcome,
    ...(m.assertions !== undefined ? { failures: m.assertions.filter((a) => a.failed).map((a) => a.message) } : {}),
    ...(m.counterexample?.raw ? { counterexample: m.counterexample.raw.trim() } : {}),
  }))

const summarizeFilteredMembers = (filtered: readonly BayleafMemberOutcome[], overallStatus: NodeVerifyDafnyResult["status"]): BayleafRunResult["status"] => {
  if (overallStatus === "Error") return "unknown"
  if (filtered.some((m) => m.outcome === "TimedOut" || m.outcome === "OutOfResource")) return "timeout"
  if (filtered.some((m) => m.outcome === "Errors")) return "sat"
  if (overallStatus === "TimedOut" || overallStatus === "OutOfResource") return "timeout"
  if (filtered.length > 0 && filtered.every((m) => m.outcome === "Correct")) return "verified"
  return "unknown"
}

/**
 * Verify a Dafny `.dfy` program in-process via `@ontoapp/bayleaf/node`.
 * Returns `undefined` when the addon cannot be imported or downloaded so callers can fall back to CLI/WASM.
 */
export const runNodeBayleaf = async (dfySource: string, opts: BayleafRunOptions): Promise<BayleafRunResult | undefined> => {
  if (!canUseBayleafNodeForDafny(opts)) return undefined
  if (opts.utf16 && !(await supportsBayleafNodeUtf16(opts.signal))) return undefined
  if (opts.arithmeticSolver && !(await supportsBayleafNodeArithmetic(opts.signal))) return undefined
  const mod = await loadBayleafNode()
  if (mod === undefined) return undefined
  const startedAt = Date.now()
  const timeoutMs = Math.max(10, opts.timeoutMs ?? DEFAULT_SOLVER_TIMEOUT_MS)
  const timeoutSecs = Math.max(1, Math.ceil(timeoutMs / 1000))
  const seed = Math.max(0, Math.floor(Number.isFinite(opts.seed ?? 0) ? (opts.seed ?? 0) : 0)) >>> 0
  const prefixes = opts.memberPrefixes ?? []
  const filterSymbol = solverSelection(prefixes)
  const flags = {
    ...(opts.arithmeticSolver ? { arithmeticSolver: opts.arithmeticSolver } : {}),
    ...(opts.utf16 ? { unicodeChar: false } : {}),
    ...(filterSymbol === undefined ? {} : { filterSymbol }),
  }
  let pass1: NodeVerifyDafnyResult
  try {
    const raced = await runNativeTask((signal) => mod.verifyDafny(dfySource, { timeoutSecs, seed, ...flags, extractCounterexample: false, signal }), timeoutMs + 500, opts.signal)
    if (!raced.ok) {
      return {
        status: "timeout",
        backendUsed: "native",
        members: [],
        reason: raced.aborted ? "bayleaf aborted by caller signal" : deadlineReason("bayleaf", timeoutMs, raced.queued),
        durationMs: Date.now() - startedAt,
        assertionCount: 0,
        solverVersionTag: getBayleafNodeVersionTag() ?? "bayleaf-node",
      }
    }
    pass1 = raced.value
  } catch {
    return undefined
  }
  const members = filterMembersByPrefixes(mapMembers(pass1.members), prefixes)
  const status = prefixes.length > 0 ? summarizeFilteredMembers(members, pass1.status) : mapDafnyStatus(pass1.status)
  let firstCe =
    prefixes.length > 0
      ? members.find((m) => m.counterexample !== undefined)?.counterexample
      : pass1.counterexample?.trim() || members.find((m) => m.counterexample !== undefined)?.counterexample
  if (status === "sat" && !firstCe) {
    const remainingMs = timeoutMs - (Date.now() - startedAt)
    if (remainingMs > 0 && !opts.signal?.aborted) {
      const ceTimeoutMs = Math.min(10_000, Math.max(1_000, remainingMs))
      const ceTimeoutSecs = Math.max(1, Math.ceil(ceTimeoutMs / 1000))
      try {
        const ceRaced = await runNativeTask(
          (signal) => mod.verifyDafny(dfySource, { timeoutSecs: ceTimeoutSecs, seed, ...flags, extractCounterexample: true, signal }),
          ceTimeoutMs + 500,
          opts.signal
        )
        if (ceRaced.ok) {
          const ceMembers = filterMembersByPrefixes(mapMembers(ceRaced.value.members), prefixes)
          for (const ceM of ceMembers) {
            if (!ceM.counterexample) continue
            const idx = members.findIndex((m) => m.name === ceM.name && m.kind === ceM.kind && m.outcome === "Errors")
            if (idx >= 0) members[idx] = { ...members[idx]!, ...(ceM.failures?.length ? { failures: ceM.failures } : {}), counterexample: ceM.counterexample }
          }
          firstCe =
            prefixes.length > 0
              ? members.find((m) => m.counterexample !== undefined)?.counterexample
              : ceRaced.value.counterexample?.trim() || members.find((m) => m.counterexample !== undefined)?.counterexample
        }
      } catch {
        /* keep pass1 sat result without CE */
      }
    }
  }
  const solverVersionTag = getBayleafNodeVersionTag() ?? `bayleaf-node-z3-${pass1.solverVersion}`
  const assertionCount = prefixes.length > 0 ? members.length : pass1.assertionCount > 0 ? pass1.assertionCount : members.length
  const fallbackReason = prefixes.length > 0 && status === "sat" ? firstCe || `bayleaf status ${status}` : pass1.reason?.trim() || firstCe || `bayleaf status ${pass1.status}`
  const reason = status !== "verified" ? fallbackReason.slice(0, 400) : undefined
  return {
    status,
    backendUsed: "native",
    members,
    ...(firstCe ? { counterexample: firstCe } : {}),
    ...(reason !== undefined ? { reason } : {}),
    durationMs: Date.now() - startedAt,
    assertionCount,
    solverVersionTag,
  }
}

/**
 * Solve an SMT-LIB2 script in-process via `@ontoapp/bayleaf/node`.
 * Returns `undefined` when the addon cannot be imported or downloaded so callers can fall back to CLI `z3`/`bayleaf smt`.
 */
export const runNodeSmt2 = async (smt2: string, opts: SmtRunOptions): Promise<NodeSmt2Outcome | undefined> => {
  if (!canUseBayleafNodeForSmt(opts)) return undefined
  const mod = await loadBayleafNode()
  if (mod === undefined) return undefined
  const timeoutMs = Math.max(10, opts.timeoutMs ?? DEFAULT_SOLVER_TIMEOUT_MS)
  const seed = Math.max(0, Math.floor(Number.isFinite(opts.seed ?? 0) ? (opts.seed ?? 0) : 0)) >>> 0
  const rlimit = opts.rlimit !== undefined && opts.rlimit > 0 ? Math.floor(opts.rlimit) : 0
  const callOpts: Record<string, unknown> = { timeoutMs, seed, ...(rlimit > 0 ? { rlimit } : {}) }
  try {
    const raced = await runNativeTask((signal) => mod.solveSmt2(smt2, { ...callOpts, signal }), timeoutMs, opts.signal)
    if (!raced.ok) {
      return {
        status: "timeout",
        reason: raced.aborted ? "z3 aborted by caller signal" : deadlineReason("z3", timeoutMs, raced.queued),
        solverVersionTag: getBayleafNodeZ3VersionTag() ?? "bayleaf-node-z3",
      }
    }
    const res = raced.value
    const solverVersionTag = res.solverVersion || (getBayleafNodeZ3VersionTag() ?? "bayleaf-node-z3")
    if (res.status === "unsat") return { status: "unsat", solverVersionTag }
    if (res.status === "sat") {
      const model = res.model?.trim()
      return { status: "sat", ...(model ? { model } : {}), solverVersionTag }
    }
    if (res.status === "unknown") {
      const isTimeout = Boolean(res.reason && /timeout|cancelled|canceled|rlimit/i.test(res.reason))
      return {
        status: isTimeout ? "timeout" : "unknown",
        reason: (res.reason?.trim() || (isTimeout ? `z3 exceeded timeout of ${timeoutMs}ms` : "z3 returned unknown")).slice(0, 400),
        solverVersionTag,
      }
    }
    return { status: "unknown", reason: (res.reason?.trim() || "bayleaf native SMT error").slice(0, 400), solverVersionTag }
  } catch {
    return undefined
  }
}
