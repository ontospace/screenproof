// lemmascript-exempt(io-adapter): Dual Bayleaf runner supporting native bayleaf CLI and Node-22-safe @ontoapp/bayleaf WASM + z3.
import { spawn, spawnSync, type ChildProcess } from "node:child_process"
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { createRequire } from "node:module"
import { tmpdir } from "node:os"
import { basename, dirname, join } from "node:path"
import { pathToFileURL } from "node:url"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import type { VcCache } from "./cache"
import { runZ3Smt2 } from "./smt"
import { checkDafnyVacuity } from "./vacuity"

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

interface BayleafWasmGlue {
  readonly version: () => string
  readonly compile_to_vcs_session_parts: (source: string, filename: string, timeoutSecs: number, memberPrefixesCsv: string, onPart: (partJson: string) => void) => string
  readonly format_counterexample: (modelSmt2: string) => string
  readonly finalize_report: (filename: string, verdictsTsv: string) => string
  readonly __wbg_set_wasm: (exports: WebAssembly.Exports) => void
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
let cachedNativePath: string | null | undefined
let cachedNativeVersion: string | undefined
let cachedWasm: BayleafWasmGlue | null | undefined
let exitHookRegistered = false

const killChildCleanly = (child: ChildProcess): void => {
  if (child.exitCode !== null || child.killed) return
  try {
    child.kill("SIGTERM")
  } catch {
    return
  }
  const timer = setTimeout(() => {
    if (child.exitCode === null)
      try {
        child.kill("SIGKILL")
      } catch {
        /* already exited */
      }
  }, 250)
  timer.unref?.()
}

const ensureExitHook = (): void => {
  if (exitHookRegistered) return
  exitHookRegistered = true
  process.once("exit", () => {
    for (const child of activeChildren) killChildCleanly(child)
  })
}

/** Return the number of currently active native `bayleaf` child processes. */
export const getActiveBayleafChildCount = (): number => activeChildren.size

/** Resolve the native `bayleaf` executable path from explicit override, `BAYLEAF_PATH`, or `PATH`. */
export const findBayleafBinary = (explicit?: string): string | undefined => {
  if (explicit !== undefined && explicit.length > 0) return existsSync(explicit) ? explicit : undefined
  const envPath = process.env.BAYLEAF_PATH
  if (envPath !== undefined && envPath.length > 0 && existsSync(envPath)) return envPath
  if (cachedNativePath !== undefined) return cachedNativePath ?? undefined
  const res = spawnSync(process.platform === "win32" ? "where" : "which", ["bayleaf"], { encoding: "utf8" })
  const hit = res.status === 0 ? res.stdout.trim().split(/\r?\n/)[0]?.trim() : undefined
  cachedNativePath = hit && hit.length > 0 ? hit : null
  return cachedNativePath ?? undefined
}

/** Return the installed native `bayleaf` version string, or `"unavailable"`. */
export const getBayleafVersion = (explicitPath?: string): string => {
  const bin = findBayleafBinary(explicitPath)
  if (bin === undefined) return "unavailable"
  if (explicitPath === undefined && cachedNativeVersion !== undefined) return cachedNativeVersion
  const res = spawnSync(bin, ["--version"], { encoding: "utf8", timeout: 3000 })
  const ver = res.status === 0 ? `bayleaf-native-${res.stdout.trim()}` : "bayleaf-native-unknown"
  if (explicitPath === undefined) cachedNativeVersion = ver
  return ver
}

/** Load `@ontoapp/bayleaf` WASM using Node-22-safe `createRequire` + `readFileSync` + `WebAssembly.Module`. */
export const loadBayleafWasm = async (): Promise<BayleafWasmGlue | undefined> => {
  if (cachedWasm !== undefined) return cachedWasm ?? undefined
  try {
    const req = createRequire(import.meta.url)
    const wasmDir = dirname(req.resolve("@ontoapp/bayleaf"))
    const wasmBytes = readFileSync(join(wasmDir, "pkg/bayleaf_wasm_bg.wasm"))
    const glue = (await import(pathToFileURL(join(wasmDir, "pkg/bayleaf_wasm_bg.js")).href)) as BayleafWasmGlue
    const inst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), { "./bayleaf_wasm_bg.js": glue as unknown as WebAssembly.ModuleImports })
    glue.__wbg_set_wasm(inst.exports)
    if (typeof inst.exports.__wbindgen_start === "function") (inst.exports.__wbindgen_start as () => void)()
    cachedWasm = glue
    return glue
  } catch {
    cachedWasm = null
    return undefined
  }
}

/** Format a raw Z3 `(get-model)` string using Bayleaf's formatter when WASM is available, else fallback cleanup. */
export const formatCounterexample = async (modelSmt2: string): Promise<string> => {
  const trimmed = modelSmt2.trim()
  if (trimmed.length === 0) return ""
  const wasm = await loadBayleafWasm()
  if (wasm !== undefined) {
    try {
      const parsed = JSON.parse(wasm.format_counterexample(trimmed)) as { readonly raw?: string }
      if (parsed.raw && parsed.raw.trim().length > 0) return parsed.raw.trim()
    } catch {
      /* fall back to raw model */
    }
  }
  return trimmed
}

const spawnNative = (
  bin: string,
  args: readonly string[],
  timeoutMs: number,
  signal: AbortSignal | undefined
): Promise<{ readonly stdout: string; readonly stderr: string; readonly code: number | null; readonly timedOut: boolean; readonly aborted: boolean }> => {
  ensureExitHook()
  return new Promise((resolve) => {
    let stdout = "",
      stderr = "",
      timedOut = false,
      aborted = false,
      settled = false
    const child = spawn(bin, [...args], { stdio: ["ignore", "pipe", "pipe"] })
    activeChildren.add(child)
    const finish = (code: number | null): void => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      signal?.removeEventListener("abort", onAbort)
      activeChildren.delete(child)
      resolve({ stdout, stderr, code, timedOut, aborted })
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
    child.stdout?.setEncoding("utf8").on("data", (c: string) => {
      stdout += c
    })
    child.stderr?.setEncoding("utf8").on("data", (c: string) => {
      stderr += c
    })
    child.on("error", () => finish(null))
    child.on("close", (code) => finish(code))
  })
}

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
  return exitOk ? "verified" : "unknown"
}

const runNativeBayleaf = async (bin: string, dfySource: string, opts: BayleafRunOptions): Promise<BayleafRunResult> => {
  const startedAt = Date.now()
  const timeoutMs = Math.max(10, opts.timeoutMs ?? 10_000)
  const timeoutSecs = Math.max(1, Math.ceil(timeoutMs / 1000))
  const solverVersionTag = getBayleafVersion(opts.bayleafPath)
  const workDir = mkdtempSync(join(tmpdir(), "screenproof-bayleaf-"))
  const safeFile = basename(opts.fileName ?? "model.dfy").replace(/[^A-Za-z0-9._-]/g, "_") || "model.dfy"
  const dfyPath = join(workDir, safeFile.endsWith(".dfy") ? safeFile : `${safeFile}.dfy`)
  try {
    writeFileSync(dfyPath, dfySource, "utf8")
    let run = await spawnNative(
      bin,
      ["verify", "--verification-time-limit", String(timeoutSecs), "--extract-counterexample", "--log-format", "json", dfyPath],
      timeoutMs,
      opts.signal
    )
    if (!run.timedOut && !run.aborted && /unrecognized|unknown option|unexpected argument/i.test(run.stderr)) {
      run = await spawnNative(bin, ["verify", "--verification-time-limit", String(timeoutSecs), dfyPath], timeoutMs, opts.signal)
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
      const firstCe = members.find((m) => m.counterexample !== undefined)?.counterexample
      const status = summarizeMembers(members, run.code === 0)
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
    if (run.code === 0 && /0 errors/.test(run.stdout))
      return { status: "verified", backendUsed: "native", members: [], durationMs: Date.now() - startedAt, assertionCount: 0, solverVersionTag }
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
  const timeoutMs = Math.max(10, opts.timeoutMs ?? 10_000)
  const timeoutSecs = Math.max(1, Math.ceil(timeoutMs / 1000))
  let sharedPreamble = ""
  const vcs: { readonly member: string; readonly kind: string; readonly smt2: string; readonly uses_shared: boolean; readonly proved_by_fast_path?: boolean }[] = []
  const statusRaw = wasm.compile_to_vcs_session_parts(dfySource, opts.fileName ?? "model.dfy", timeoutSecs, "", (partJson) => {
    const part = JSON.parse(partJson) as { shared_preamble?: string; vcs?: typeof vcs }
    if (typeof part.shared_preamble === "string") sharedPreamble = part.shared_preamble
    if (Array.isArray(part.vcs)) vcs.push(...part.vcs)
  })
  const compiled = JSON.parse(statusRaw) as { readonly ok: boolean; readonly diagnostics?: readonly { readonly message: string }[]; readonly complete?: boolean }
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
  const members: BayleafMemberOutcome[] = []
  let firstCe: string | undefined
  for (const vc of vcs) {
    if (vc.proved_by_fast_path) {
      members.push({ name: vc.member, kind: vc.kind, outcome: "Correct" })
      continue
    }
    const baseQuery = vc.uses_shared ? `${sharedPreamble}\n${vc.smt2}` : vc.smt2
    const withModel = baseQuery.includes("(get-model)") ? baseQuery : `${baseQuery.trimEnd()}\n(get-model)\n`
    let res = await runZ3Smt2(withModel, { logic: "ALL", timeoutMs, seed: opts.seed ?? 0, z3Path: opts.z3Path, signal: opts.signal, skipVacuityCheck: true })
    if (res.status === "unknown" && withModel.includes("(set-option :smt.mbqi false)")) {
      const retry = await runZ3Smt2(withModel.replace("(set-option :smt.mbqi false)", "(set-option :smt.mbqi true)"), {
        logic: "ALL",
        timeoutMs,
        seed: opts.seed ?? 0,
        z3Path: opts.z3Path,
        signal: opts.signal,
        skipVacuityCheck: true,
      })
      if (retry.status !== "unknown") res = retry
    }
    if (res.status === "unavailable")
      return {
        status: "unavailable",
        backendUsed: "wasm",
        members,
        reason: "z3 is required to solve @ontoapp/bayleaf WASM VCs",
        durationMs: Date.now() - startedAt,
        assertionCount: members.length,
        solverVersionTag,
      }
    if (res.status === "unsat") members.push({ name: vc.member, kind: vc.kind, outcome: "Correct" })
    else if (res.status === "sat") {
      const ce = res.model ? await formatCounterexample(res.model) : undefined
      if (firstCe === undefined && ce !== undefined) firstCe = ce
      members.push({ name: vc.member, kind: vc.kind, outcome: "Errors", ...(ce !== undefined ? { counterexample: ce } : {}) })
    } else members.push({ name: vc.member, kind: vc.kind, outcome: res.status === "timeout" ? "TimedOut" : "Inconclusive" })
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

/**
 * Prove a Dafny `.dfy` program with native `bayleaf` or Node-22-safe `@ontoapp/bayleaf` WASM + `z3`.
 * Rejects vacuous Dafny files, caches results when `cache` is provided, and mints an unforgeable `EngineReceipt`.
 */
export const proveDafnyWithBayleaf = async (dfySource: string, opts: BayleafRunOptions = {}): Promise<BayleafRunResult> => {
  const startedAt = Date.now()
  const timeoutMs = Math.max(10, opts.timeoutMs ?? 10_000)
  const seed = opts.seed ?? 0
  const ruleId = opts.ruleId ?? "screenproof/bayleaf"
  const backend = opts.backend ?? "auto"
  const queryDigest = computeDigest(dfySource)
  const vacuity = opts.skipVacuityCheck ? { vacuous: false, assertionCount: (dfySource.match(/\b(ensures|assert)\b/g) ?? []).length, reasons: [] } : checkDafnyVacuity(dfySource)
  if (vacuity.vacuous)
    return {
      status: "unknown",
      members: [],
      reason: `vacuous Dafny program rejected: ${vacuity.reasons.join("; ")}`,
      durationMs: Date.now() - startedAt,
      assertionCount: vacuity.assertionCount,
      solverVersionTag: "vacuity-guard",
    }
  const nativeBin = backend === "wasm" ? undefined : findBayleafBinary(opts.bayleafPath)
  const chosenTag = nativeBin !== undefined ? getBayleafVersion(opts.bayleafPath) : "bayleaf-wasm"
  const cacheKey = { solverVersionTag: chosenTag, logic: "DAFNY", timeoutMs, seed, queryDigest }
  const cached = opts.cache?.get(cacheKey)
  if (cached !== undefined && (cached.status === "verified" || cached.status === "sat" || cached.status === "unknown" || cached.status === "timeout")) {
    const assertionCount = Math.max(cached.assertionCount ?? 0, vacuity.assertionCount)
    const receipt =
      cached.status === "verified" && assertionCount > 0 ? mintEngineReceipt({ ruleId, engine: "bayleaf", status: "verified", queryDigest, assertionCount }) : undefined
    return {
      status: cached.status,
      ...(cached.backend === "native" || cached.backend === "wasm" ? { backendUsed: cached.backend } : {}),
      members: [],
      ...(cached.counterexample !== undefined ? { counterexample: cached.counterexample } : {}),
      ...(cached.reason !== undefined ? { reason: cached.reason } : {}),
      ...(receipt !== undefined ? { receipt } : {}),
      cached: true,
      durationMs: Date.now() - startedAt,
      assertionCount,
      solverVersionTag: chosenTag,
    }
  }
  const res =
    nativeBin !== undefined
      ? await runNativeBayleaf(nativeBin, dfySource, opts)
      : backend === "native"
        ? {
            status: "unavailable" as const,
            members: [],
            reason: "native bayleaf binary not found",
            durationMs: Date.now() - startedAt,
            assertionCount: 0,
            solverVersionTag: "unavailable",
          }
        : await runWasmBayleaf(dfySource, opts)
  if (res.status !== "unavailable")
    opts.cache?.set(cacheKey, {
      status: res.status,
      ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
      ...(res.reason !== undefined ? { reason: res.reason } : {}),
      assertionCount: Math.max(res.assertionCount, vacuity.assertionCount),
      ...(res.backendUsed !== undefined ? { backend: res.backendUsed } : {}),
    })
  const assertionCount = Math.max(res.assertionCount, vacuity.assertionCount)
  const receipt = res.status === "verified" && assertionCount > 0 ? mintEngineReceipt({ ruleId, engine: "bayleaf", status: "verified", queryDigest, assertionCount }) : undefined
  return { ...res, assertionCount, ...(receipt !== undefined ? { receipt } : {}), cached: false }
}
