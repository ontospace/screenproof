// lemmascript-exempt(io-adapter): Shared Bayleaf UI machine proving helper and standalone `screenproof prove` CLI command.
import { existsSync, readFileSync, statSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import { createReceipt, type ReceiptClaim, type ReceiptFinding } from "../receipt"
import { createVcCache, resolveDefaultVcCacheDir, type VcCache } from "../verify/cache"
import { proveUiMachineSource } from "../verify/core"
import { isUiMachineSource } from "../verify/harness"
import { runPool } from "../verify/pool"
import { EXIT_CANCELLED, type ParsedCli } from "./cli-args"
import { emitReceipt } from "./commands"
import { createDeadlineSignal } from "./commands-doctor"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { scanProjectFiles } from "./fs-scan"

export const resolveCache = (cli: ParsedCli, rootDir: string) => {
  if (cli.noCache) return undefined
  const diskDir = cli.cacheDir !== undefined ? resolve(cli.cacheDir) : resolveDefaultVcCacheDir(rootDir)
  return createVcCache({ diskDir })
}

const MAX_MACHINE_BYTES = 2 * 1024 * 1024

export const findMachineCandidates = (
  absTarget: string,
  scan: { readonly rootDir: string; readonly files: readonly string[] },
  opts: { readonly isSingleFile?: boolean; readonly onlyFiles?: ReadonlySet<string> } = {}
): string[] => {
  if (opts.isSingleFile) return [absTarget]
  const out: string[] = []
  for (const rel of scan.files) {
    if (!/\.(?:ts|tsx)$/.test(rel)) continue
    if (opts.onlyFiles !== undefined && !opts.onlyFiles.has(rel)) continue
    const abs = join(scan.rootDir, rel)
    try {
      const st = statSync(abs, { throwIfNoEntry: false })
      if (!st || !st.isFile() || st.size > MAX_MACHINE_BYTES) continue
      if (isUiMachineSource(readFileSync(abs, "utf8"))) out.push(abs)
    } catch {
      // Skip unreadable files during candidate discovery.
    }
  }
  return out
}

export const proveCandidateMachines = async (
  candidates: readonly string[],
  opts: { rootDir: string; isSingleFile: boolean; target: string; timeoutMs: number; vcCache?: VcCache; seed?: number; signal: AbortSignal; callerSignal: AbortSignal }
): Promise<{ proved: ReceiptClaim[]; findings: ReceiptFinding[]; cancelled: boolean }> => {
  const proved: ReceiptClaim[] = []
  const findings: ReceiptFinding[] = []
  let abortedForCap = false
  const recordOutcome = (rel: string, res: Awaited<ReturnType<typeof proveUiMachineSource>>): void => {
    if (res.ok && res.level === "smt-proved" && res.receipt !== undefined) {
      proved.push({ subject: rel, property: "Invariant preservation", level: "smt-proved", detail: `Proved via Bayleaf (${res.backendUsed ?? "auto"}).` })
    } else if (res.status === "refuted" || res.status === "vacuous") {
      findings.push({
        severity: "error",
        code: `prove/${res.status}`,
        location: rel,
        message: res.reason ?? `Proof ${res.status}.`,
        ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
      })
    } else {
      findings.push({ severity: "inconclusive", code: `prove/${res.status}`, location: rel, message: res.reason ?? `Proof status: ${res.status}.` })
    }
  }
  const poolRes = await runPool(
    candidates,
    async (absFile, _idx, sig) => {
      const rel = opts.isSingleFile ? opts.target : relative(opts.rootDir, absFile)
      if (sig.aborted) {
        abortedForCap = true
        return
      }
      let src: string
      try {
        src = readFileSync(absFile, "utf8")
      } catch {
        return
      }
      const res = await proveUiMachineSource(src, {
        fileName: rel,
        timeoutMs: opts.timeoutMs,
        ...(opts.vcCache ? { cache: opts.vcCache } : {}),
        ...(opts.seed !== undefined ? { seed: opts.seed } : {}),
        signal: sig,
      })
      if (!opts.callerSignal.aborted) recordOutcome(rel, res)
    },
    { signal: opts.signal }
  ).catch((err: unknown) => {
    if (opts.callerSignal.aborted) return "cancelled" as const
    if (!opts.signal.aborted) throw err
    abortedForCap = true
    return "aborted" as const
  })
  if (poolRes === "cancelled" || opts.callerSignal.aborted) return { proved, findings, cancelled: true }
  if (abortedForCap || poolRes === "aborted") {
    findings.push({ severity: "inconclusive", code: "cap/max-duration", location: opts.target, message: "Proof run hit --max-duration cap." })
  }
  return { proved, findings, cancelled: false }
}

/** Run `screenproof prove [PATH]` using the zero-`lsc` TypeScript -> HIR -> Dafny -> Bayleaf pipeline. */
export const runProveCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  const startMs = performance.now()
  const target = cli.positionals[0] ?? "."
  const absTarget = resolve(target)
  const deadline = createDeadlineSignal(callerSignal, cli.maxDuration)
  try {
    const scan = scanProjectFiles(absTarget, {
      ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
      ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
      signal: deadline.signal,
    })
    if (callerSignal.aborted) return EXIT_CANCELLED
    const isSingleFile = existsSync(absTarget) && statSync(absTarget).isFile()
    const candidates = findMachineCandidates(absTarget, scan, { isSingleFile })
    const vcCache = resolveCache(cli, scan.rootDir)
    const { proved, findings, cancelled } = await proveCandidateMachines(candidates, {
      rootDir: scan.rootDir,
      isSingleFile,
      target,
      timeoutMs: cli.maxDuration ?? 10_000,
      ...(vcCache ? { vcCache } : {}),
      ...(cli.seed !== undefined ? { seed: cli.seed } : {}),
      signal: deadline.signal,
      callerSignal,
    })
    if (cancelled) return EXIT_CANCELLED
    if (candidates.length === 0)
      findings.push({ severity: "inconclusive", code: "prove/no-machines", location: target, message: "No flat-export UI machines (init/update/invariant) found." })
    const receipt = createReceipt({ target, proved, findings, engine: "bayleaf" })
    const exitCode = exitCodeForReceipt(
      receipt.passed,
      receipt.inconclusive,
      isStrict(cli),
      callerSignal.aborted,
      findings.filter((f) => f.severity === "warning").length,
      cli.maxWarnings
    )
    emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs, baseDir: scan.rootDir })
    return exitCode
  } finally {
    deadline.cleanup()
  }
}
