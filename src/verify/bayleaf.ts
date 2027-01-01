// Dual Bayleaf runner supporting native bayleaf CLI and Node-22-safe @ontoapp/bayleaf WASM + z3.
import type { ChildProcess } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { basename, join } from "node:path"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import { findBayleafBinary, formatCounterexample, getBayleafVersion, loadBayleafWasm } from "./bayleaf-bin"
import { canUseBayleafNodeForDafny, getBayleafNodeVersionTag, runNodeBayleaf } from "./bayleaf-node"
import { killProcessTree, spawnNativeBayleaf } from "./bayleaf-spawn"
import type { VcCache } from "./cache"
import { PoolAbortedError, runPool } from "./pool"
import { getZ3Version, runZ3Smt2 } from "./smt"
import { DEFAULT_SOLVER_TIMEOUT_MS } from "./timeouts"
import { checkDafnyVacuity } from "./vacuity"

export { findBayleafBinary, formatCounterexample, getBayleafVersion, killProcessTree, loadBayleafWasm }

export type BayleafBackend = "auto" | "native" | "wasm"
export interface BayleafMemberOutcome {
  readonly name: string
  readonly kind: string
  readonly outcome: "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive"
  readonly counterexample?: string
}
export interface BayleafRunOptions {
  readonly fileName?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly ruleId?: string
  readonly backend?: BayleafBackend
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly skipVacuityCheck?: boolean
  readonly memberPrefixes?: readonly string[]
}
export interface BayleafRunResult {
  readonly status: "verified" | "sat" | "unknown" | "timeout" | "unavailable"
  readonly backendUsed?: "native" | "wasm"
  readonly members: readonly BayleafMemberOutcome[]
  readonly counterexample?: string
  readonly reason?: string
  readonly receipt?: EngineReceipt
  readonly cached?: boolean
  readonly durationMs: number
  readonly assertionCount: number
  readonly solverVersionTag: string
}

interface RawJsonReport {
  readonly version: number
  readonly members: readonly {
    readonly name: string
    readonly kind: string
    readonly outcome: BayleafMemberOutcome["outcome"]
    readonly counterexample?: { readonly raw: string } | null
  }[]
}

const activeChildren = new Set<ChildProcess>()
let exitHookRegistered = false

const ensureExitHook = (): void => {
  if (exitHookRegistered) return
  exitHookRegistered = true
  process.once("exit", () => {
    for (const child of activeChildren) killProcessTree(child, true)
  })
}

/** Return the number of currently active native `bayleaf` child processes. */
export const getActiveBayleafChildCount = (): number => activeChildren.size

const spawnNative = (bin: string, args: readonly string[], timeoutMs: number, signal: AbortSignal | undefined) =>
  bin.endsWith(".mjs")
    ? spawnNativeBayleaf(process.execPath, [bin, ...args], timeoutMs, signal, activeChildren, ensureExitHook)
    : spawnNativeBayleaf(bin, args, timeoutMs, signal, activeChildren, ensureExitHook)

const parseJsonReport = (stdout: string): RawJsonReport | undefined => {
  const lines = stdout.trim().split(/\r?\n/)
  for (let i = lines.length - 1; i >= 0; i -= 1) {
    const line = lines[i]?.trim() ?? ""
    if (line.startsWith('{"version":')) {
      try {
        return JSON.parse(line) as RawJsonReport
      } catch {
        return undefined
      }
    }
  }
  return undefined
}

const summarizeMembers = (members: readonly BayleafMemberOutcome[], exitOk: boolean): BayleafRunResult["status"] => {
  if (members.some((m) => m.outcome === "TimedOut" || m.outcome === "OutOfResource")) return "timeout"
  if (members.some((m) => m.outcome === "Errors")) return "sat"
  if (members.length > 0 && members.every((m) => m.outcome === "Correct") && exitOk) return "verified"
  if (members.some((m) => m.outcome === "Inconclusive")) return "unknown"
  return "unknown"
}

const runNativeBayleaf = async (bin: string, dfySource: string, opts: BayleafRunOptions): Promise<BayleafRunResult> => {
  const startedAt = Date.now()
  const timeoutMs = Math.max(10, opts.timeoutMs ?? DEFAULT_SOLVER_TIMEOUT_MS)
  const solverVersionTag = getBayleafVersion(opts.bayleafPath)
  const workDir = mkdtempSync(join(tmpdir(), "screenproof-bayleaf-"))
  const safeFile = basename(opts.fileName ?? "model.dfy").replace(/[^A-Za-z0-9._-]/g, "_") || "model.dfy"
  const dfyPath = join(workDir, safeFile.endsWith(".dfy") ? safeFile : `${safeFile}.dfy`)
  try {
    writeFileSync(dfyPath, dfySource, "utf8")
    const filterArgs = (opts.memberPrefixes ?? []).flatMap((prefix) => ["--filter-symbol", prefix])
    let run = await spawnNative(bin, ["verify", "--log-format", "json", ...filterArgs, dfyPath], timeoutMs, opts.signal)
    if (!run.timedOut && !run.aborted && /unrecognized|unknown option|unexpected argument/i.test(run.stderr)) {
      if (filterArgs.length > 0 && /filter-symbol/i.test(run.stderr)) {
        return {
          status: "unknown",
          backendUsed: "native",
          members: [],
          reason: `bayleaf CLI rejected --filter-symbol: ${run.stderr.trim()}`.slice(0, 400),
          durationMs: Date.now() - startedAt,
          assertionCount: 0,
          solverVersionTag,
        }
      }
      run = await spawnNative(bin, ["verify", ...filterArgs, dfyPath], timeoutMs, opts.signal)
    }
    if (run.aborted || run.timedOut) {
      return {
        status: "timeout",
        backendUsed: "native",
        members: [],
        reason: run.aborted ? "bayleaf aborted by caller signal" : `bayleaf exceeded timeout of ${timeoutMs}ms`,
        durationMs: Date.now() - startedAt,
        assertionCount: 0,
        solverVersionTag,
      }
    }
    const report = parseJsonReport(run.stdout)
    if (report !== undefined) {
      const members: BayleafMemberOutcome[] = report.members.map((m) => ({
        name: m.name,
        kind: m.kind,
        outcome: m.outcome,
        ...(m.counterexample?.raw ? { counterexample: m.counterexample.raw.trim() } : {}),
      }))
      const status = summarizeMembers(members, run.code === 0)
      if (status === "sat" && !members.some((m) => m.counterexample !== undefined)) {
        const ceMembers = members.filter((m) => m.outcome === "Errors")
        const ceTarget = ceMembers[0]
        const remainingMs = Math.min(10_000, Math.max(250, timeoutMs - (Date.now() - startedAt)))
        if (ceTarget !== undefined && remainingMs > 0) {
          const ceRun = await spawnNative(bin, ["verify", "--log-format", "json", "--extract-counterexample", "--filter-symbol", ceTarget.name, dfyPath], remainingMs, opts.signal)
          const ceReport = !ceRun.timedOut && !ceRun.aborted ? parseJsonReport(ceRun.stdout) : undefined
          const ceMatch = ceReport?.members.find((m) => m.counterexample?.raw)
          if (ceMatch?.counterexample?.raw) {
            const idx = members.findIndex((m) => m.name === ceTarget.name)
            if (idx >= 0) members[idx] = { ...members[idx]!, counterexample: ceMatch.counterexample.raw.trim() }
          }
        }
      }
      const firstCe = members.find((m) => m.counterexample !== undefined)?.counterexample
      return {
        status,
        backendUsed: "native",
        members,
        ...(firstCe !== undefined ? { counterexample: firstCe } : {}),
        ...(status !== "verified" ? { reason: (run.stderr.trim() || firstCe || `bayleaf exit ${String(run.code)}`).slice(0, 400) } : {}),
        durationMs: Date.now() - startedAt,
        assertionCount: members.length,
        solverVersionTag,
      }
    }
    if (run.code === 0) {
      const m = /(\d+)\s+verified,\s*0\s+errors/.exec(run.stdout)
      const count = m?.[1] !== undefined ? Number(m[1]) : 0
      if (count > 0) {
        return { status: "verified", backendUsed: "native", members: [], durationMs: Date.now() - startedAt, assertionCount: count, solverVersionTag }
      }
    }
    const combined = `${run.stderr}\n${run.stdout}`.trim()
    const isSat = /could not be proved|Counterexample:/i.test(combined)
    return {
      status: isSat ? "sat" : "unknown",
      backendUsed: "native",
      members: [],
      ...(isSat ? { counterexample: combined.slice(0, 1000) } : {}),
      reason: combined.slice(0, 400) || `bayleaf exited with ${String(run.code)}`,
      durationMs: Date.now() - startedAt,
      assertionCount: 0,
      solverVersionTag,
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true })
  }
}

const runWasmBayleaf = async (dfySource: string, opts: BayleafRunOptions): Promise<BayleafRunResult> => {
  const startedAt = Date.now()
  const wasm = await loadBayleafWasm()
  if (wasm === undefined)
    return {
      status: "unavailable",
      backendUsed: "wasm",
      members: [],
      reason: "@ontoapp/bayleaf WASM package is unavailable",
      durationMs: Date.now() - startedAt,
      assertionCount: 0,
      solverVersionTag: "unavailable",
    }
  const solverVersionTag = `bayleaf-wasm-${wasm.version()}`
  const timeoutMs = Math.max(10, opts.timeoutMs ?? DEFAULT_SOLVER_TIMEOUT_MS)
  const timeoutSecs = Math.max(1, Math.ceil(timeoutMs / 1000))
  let sharedPreamble = ""
  const vcs: { readonly member: string; readonly kind: string; readonly smt2: string; readonly uses_shared: boolean; readonly proved_by_fast_path?: boolean }[] = []
  let compiled: { readonly ok: boolean; readonly diagnostics?: readonly { readonly message: string }[]; readonly complete?: boolean }
  try {
    const prefixesCsv = (opts.memberPrefixes ?? []).join(",")
    const statusRaw = wasm.compile_to_vcs_session_parts(dfySource, opts.fileName ?? "model.dfy", timeoutSecs, prefixesCsv, (partJson) => {
      const part = JSON.parse(partJson) as { shared_preamble?: string; vcs?: typeof vcs }
      if (typeof part.shared_preamble === "string") sharedPreamble = part.shared_preamble
      if (Array.isArray(part.vcs)) vcs.push(...part.vcs)
    })
    compiled = JSON.parse(statusRaw) as typeof compiled
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err)
    return {
      status: "unknown",
      backendUsed: "wasm",
      members: [],
      reason: `Bayleaf WASM compilation failed: ${msg}`.slice(0, 400),
      durationMs: Date.now() - startedAt,
      assertionCount: 0,
      solverVersionTag,
    }
  }
  if (!compiled.ok || compiled.complete === false) {
    return {
      status: "unknown",
      backendUsed: "wasm",
      members: [],
      reason: (compiled.diagnostics?.map((d) => d.message).join("; ") ?? "Dafny compilation failed in Bayleaf WASM").slice(0, 400),
      durationMs: Date.now() - startedAt,
      assertionCount: 0,
      solverVersionTag,
    }
  }
  let vcResults: readonly { readonly outcome?: BayleafMemberOutcome; readonly unavailable?: boolean; readonly ce?: string }[]
  try {
    vcResults = await runPool(
      vcs,
      async (vc, _idx, signal): Promise<{ readonly outcome?: BayleafMemberOutcome; readonly unavailable?: boolean; readonly ce?: string }> => {
        if (vc.proved_by_fast_path) {
          return { outcome: { name: vc.member, kind: vc.kind, outcome: "Correct" } }
        }
        const baseQuery = vc.uses_shared ? `${sharedPreamble}\n${vc.smt2}` : vc.smt2
        const withModel = baseQuery.includes("(get-model)") ? baseQuery : `${baseQuery.trimEnd()}\n(get-model)\n`
        let res = await runZ3Smt2(withModel, { logic: "ALL", timeoutMs, seed: opts.seed ?? 0, z3Path: opts.z3Path, cache: opts.cache, signal, skipVacuityCheck: true })
        if (res.status === "unknown" && withModel.includes("(set-option :smt.mbqi false)")) {
          const retry = await runZ3Smt2(withModel.replace("(set-option :smt.mbqi false)", "(set-option :smt.mbqi true)"), {
            logic: "ALL",
            timeoutMs: Math.min(timeoutMs, 1500),
            rlimit: 500_000,
            seed: opts.seed ?? 0,
            z3Path: opts.z3Path,
            cache: opts.cache,
            signal,
            skipVacuityCheck: true,
          })
          if (retry.status !== "unknown") res = retry
        }
        if (res.status === "unavailable") return { unavailable: true }
        if (res.status === "unsat") return { outcome: { name: vc.member, kind: vc.kind, outcome: "Correct" } }
        if (res.status === "sat") {
          const ce = res.model ? await formatCounterexample(res.model) : undefined
          return { outcome: { name: vc.member, kind: vc.kind, outcome: "Errors", ...(ce !== undefined ? { counterexample: ce } : {}) }, ...(ce !== undefined ? { ce } : {}) }
        }
        return { outcome: { name: vc.member, kind: vc.kind, outcome: res.status === "timeout" ? "TimedOut" : "Inconclusive" } }
      },
      { signal: opts.signal }
    )
  } catch (err) {
    if (err instanceof PoolAbortedError || opts.signal?.aborted) {
      return {
        status: "timeout",
        backendUsed: "wasm",
        members: [],
        reason: "bayleaf aborted by caller signal",
        durationMs: Date.now() - startedAt,
        assertionCount: 0,
        solverVersionTag,
      }
    }
    throw err
  }
  const members: BayleafMemberOutcome[] = []
  let firstCe: string | undefined
  for (const r of vcResults) {
    if (r.outcome !== undefined) members.push(r.outcome)
    if (firstCe === undefined && r.ce !== undefined) firstCe = r.ce
    if (r.unavailable) {
      return {
        status: "unavailable",
        backendUsed: "wasm",
        members,
        reason: "external z3 is required for the @ontoapp/bayleaf WASM fallback when the native @ontoapp/bayleaf/node addon (which bundles Z3 in-process) is unavailable",
        durationMs: Date.now() - startedAt,
        assertionCount: members.length,
        solverVersionTag,
      }
    }
  }
  const status = summarizeMembers(members, true)
  return {
    status,
    backendUsed: "wasm",
    members,
    ...(firstCe !== undefined ? { counterexample: firstCe } : {}),
    ...(status !== "verified" && firstCe !== undefined ? { reason: firstCe.slice(0, 400) } : {}),
    durationMs: Date.now() - startedAt,
    assertionCount: members.length,
    solverVersionTag,
  }
}

const makeBayleafFail = (status: "unknown" | "unavailable", reason: string, startedAt: number, assertionCount: number, solverVersionTag: string): BayleafRunResult => ({
  status,
  members: [],
  reason,
  durationMs: Date.now() - startedAt,
  assertionCount,
  solverVersionTag,
})

const mintBayleafReceipt = (ruleId: string, status: BayleafRunResult["status"], queryDigest: string, assertionCount: number) =>
  status === "verified" && assertionCount > 0 ? mintEngineReceipt({ ruleId, engine: "bayleaf", status: "verified", queryDigest, assertionCount }) : undefined

/**
 * Prove a Dafny `.dfy` program with native `bayleaf` or `@ontoapp/bayleaf` WASM + `z3`.
 * Rejects vacuous Dafny files, caches results when `cache` is provided, and mints an `EngineReceipt`.
 */
export const proveDafnyWithBayleaf = async (dfySource: string, opts: BayleafRunOptions = {}): Promise<BayleafRunResult> => {
  const startedAt = Date.now(),
    timeoutMs = Math.max(10, opts.timeoutMs ?? DEFAULT_SOLVER_TIMEOUT_MS),
    seed = opts.seed ?? 0
  const ruleId = opts.ruleId ?? "screenproof/bayleaf",
    backend = opts.backend ?? "auto"
  const prefixesKey = (opts.memberPrefixes ?? []).join(",")
  const queryDigest = computeDigest(prefixesKey.length > 0 ? `${prefixesKey}\0${dfySource}` : dfySource)
  const vacuity = opts.skipVacuityCheck ? { vacuous: false, assertionCount: (dfySource.match(/\b(ensures|assert)\b/g) ?? []).length, reasons: [] } : checkDafnyVacuity(dfySource)
  if (vacuity.vacuous) return makeBayleafFail("unknown", `vacuous Dafny program rejected: ${vacuity.reasons.join("; ")}`, startedAt, vacuity.assertionCount, "vacuity-guard")
  const nodeEligible = canUseBayleafNodeForDafny(opts)
  const nodeTag = nodeEligible ? getBayleafNodeVersionTag() : undefined
  const nativeBin = backend === "wasm" ? undefined : findBayleafBinary(opts.bayleafPath)
  const chosenTag =
    nodeTag ??
    (nativeBin !== undefined ? getBayleafVersion(opts.bayleafPath) : `bayleaf-wasm-${(await loadBayleafWasm())?.version() ?? "unavailable"}+z3-${getZ3Version(opts.z3Path)}`)
  const cacheKey = { solverVersionTag: chosenTag, logic: "DAFNY", timeoutMs, seed, queryDigest, rlimit: 0, skipVacuityCheck: opts.skipVacuityCheck === true }
  const cached = opts.cache?.get(cacheKey)
  if (
    cached !== undefined &&
    (cached.status === "verified" || cached.status === "sat" || cached.status === "unknown" || cached.status === "timeout") &&
    cached.members !== undefined &&
    !(cached.status === "sat" && cached.members.length === 0)
  ) {
    const assertionCount = cached.assertionCount ?? 0
    const receipt = mintBayleafReceipt(ruleId, cached.status, queryDigest, assertionCount)
    return {
      status: cached.status,
      members: cached.members,
      cached: true,
      durationMs: Date.now() - startedAt,
      assertionCount,
      solverVersionTag: chosenTag,
      ...(cached.backend === "native" || cached.backend === "wasm" ? { backendUsed: cached.backend } : {}),
      ...(cached.counterexample !== undefined ? { counterexample: cached.counterexample } : {}),
      ...(cached.reason !== undefined ? { reason: cached.reason } : {}),
      ...(receipt !== undefined ? { receipt } : {}),
    }
  }
  const nodeRes = nodeEligible ? await runNodeBayleaf(dfySource, opts) : undefined
  const res =
    nodeRes ??
    (nativeBin !== undefined
      ? await runNativeBayleaf(nativeBin, dfySource, opts)
      : backend === "native"
        ? makeBayleafFail("unavailable", "native bayleaf binary not found", startedAt, 0, "unavailable")
        : await runWasmBayleaf(dfySource, opts))
  if (res.status !== "unavailable") {
    const writeKey = { ...cacheKey, solverVersionTag: res.solverVersionTag }
    opts.cache?.set(writeKey, {
      status: res.status,
      members: res.members,
      assertionCount: res.assertionCount,
      ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
      ...(res.reason !== undefined ? { reason: res.reason } : {}),
      ...(res.backendUsed !== undefined ? { backend: res.backendUsed } : {}),
    })
  }
  const receipt = mintBayleafReceipt(ruleId, res.status, queryDigest, res.assertionCount)
  return { ...res, ...(receipt !== undefined ? { receipt } : {}), cached: false }
}
