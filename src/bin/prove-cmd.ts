// Shared Bayleaf UI machine proving helper and standalone `screenproof prove` CLI command.
import { existsSync, readFileSync, statSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import { createReceipt, type ReceiptClaim, type ReceiptFinding } from "../receipt"
import { createVcCache, resolveDefaultVcCacheDir, type VcCache } from "../verify/cache"
import { proveUiMachineSource } from "../verify/core"
import { isUiMachineSource } from "../verify/harness"
import { runPool } from "../verify/pool"
import { isScriptFile } from "../verify/script-files"
import { hasContractDirective, verifyTsFilesWithBayleaf } from "../verify/ts-dafny/index"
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

const collectCandidates = (
  scan: { readonly rootDir: string; readonly files: readonly string[] },
  predicate: (source: string) => boolean,
  onlyFiles?: ReadonlySet<string>
): string[] => {
  const out: string[] = []
  for (const rel of scan.files) {
    if (!isScriptFile(rel)) continue
    if (onlyFiles !== undefined && !onlyFiles.has(rel)) continue
    const abs = join(scan.rootDir, rel)
    try {
      const st = statSync(abs, { throwIfNoEntry: false })
      if (!st || !st.isFile() || st.size > MAX_MACHINE_BYTES) continue
      if (predicate(readFileSync(abs, "utf8"))) out.push(abs)
    } catch {
      // Skip unreadable files during candidate discovery.
    }
  }
  return out
}

export const findMachineCandidates = (
  absTarget: string,
  scan: { readonly rootDir: string; readonly files: readonly string[] },
  opts: { readonly isSingleFile?: boolean; readonly onlyFiles?: ReadonlySet<string> } = {}
): string[] => {
  if (opts.isSingleFile) {
    try {
      return isUiMachineSource(readFileSync(absTarget, "utf8")) ? [absTarget] : []
    } catch {
      return []
    }
  }
  return collectCandidates(scan, isUiMachineSource, opts.onlyFiles)
}

export const proveCandidateMachines = async (
  candidates: readonly string[],
  opts: { rootDir: string; isSingleFile: boolean; target: string; timeoutMs?: number; vcCache?: VcCache; seed?: number; signal: AbortSignal; callerSignal: AbortSignal }
): Promise<{ proved: ReceiptClaim[]; findings: ReceiptFinding[]; cancelled: boolean }> => {
  const proved: ReceiptClaim[] = []
  const findings: ReceiptFinding[] = []
  let abortedForCap = false
  const recordOutcome = (rel: string, res: Awaited<ReturnType<typeof proveUiMachineSource>>): void => {
    if (res.ok && res.level === "smt-proved" && res.receipt !== undefined) {
      proved.push({ subject: rel, property: "Invariant preservation", level: "smt-proved", detail: `Proved (${res.backendUsed ?? "auto"}).` })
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
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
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

const findContractCandidates = (
  absTarget: string,
  scan: { readonly rootDir: string; readonly files: readonly string[] },
  opts: { readonly isSingleFile?: boolean; readonly onlyFiles?: ReadonlySet<string> } = {}
): string[] => {
  if (opts.isSingleFile) {
    try {
      return hasContractDirective(readFileSync(absTarget, "utf8")) ? [absTarget] : []
    } catch {
      return []
    }
  }
  return collectCandidates(scan, hasContractDirective, opts.onlyFiles)
}

const proveContractCandidates = async (
  candidates: readonly string[],
  opts: { rootDir: string; isSingleFile: boolean; target: string; timeoutMs?: number; vcCache?: VcCache; signal: AbortSignal }
): Promise<{ proved: ReceiptClaim[]; findings: ReceiptFinding[] }> => {
  if (candidates.length === 0) return { proved: [], findings: [] }
  const files = candidates.map((absFile) => ({
    filePath: opts.isSingleFile ? opts.target : relative(opts.rootDir, absFile).replaceAll("\\", "/"),
    code: readFileSync(absFile, "utf8"),
  }))
  const results = await verifyTsFilesWithBayleaf(files, {
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    resolveImports: true,
    readFile: (p) => {
      const abs = existsSync(p) ? p : resolve(opts.rootDir, p)
      return existsSync(abs) ? readFileSync(abs, "utf8") : undefined
    },
    ...(opts.vcCache ? { cache: opts.vcCache } : {}),
    signal: opts.signal,
  })
  const proved: ReceiptClaim[] = []
  const findings: ReceiptFinding[] = []
  for (const res of results) {
    const reason = res.reason ?? "Contract check completed."
    if (res.status === "verified") {
      if (res.trustBoundary.length > 0) {
        const note = res.trustBoundary.map((t) => `${t.name}: ${t.reason}`).join("; ")
        findings.push({
          severity: "warning",
          code: "ts/contract-error",
          location: res.filePath,
          message: `Verification succeeded with trust boundary caveats: ${note}`,
        })
      } else {
        proved.push({ subject: res.filePath, property: `ts-dafny (${res.verifiedCount} contract(s))`, level: "smt-proved", detail: reason })
      }
    } else if (res.status === "sat" || res.status === "error") {
      for (const f of res.findings) {
        findings.push({
          severity: f.severity === "info" ? "warning" : f.severity,
          ...(f.level === undefined ? {} : { level: f.level }),
          code: f.ruleId,
          location: `${f.filePath}:${f.line}`,
          message: f.message,
          ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
        })
      }
      if (res.findings.length === 0) findings.push({ severity: "error", code: "ts/contract-violation", location: res.filePath, message: reason })
    } else if (res.status === "unavailable") {
      findings.push({ severity: "inconclusive", code: "ts/contract-unavailable", location: res.filePath, message: reason })
    } else if (res.status === "unknown" || res.status === "timeout") {
      findings.push({ severity: "inconclusive", code: "ts/contract-error", location: res.filePath, message: reason })
    }
  }
  return { proved, findings }
}

/** Run `screenproof prove [PATH]` using the zero-`lsc` source -> HIR/Dafny -> Bayleaf pipelines. */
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
    const machineCandidates = findMachineCandidates(absTarget, scan, { isSingleFile })
    const contractCandidates = findContractCandidates(absTarget, scan, { isSingleFile })
    const vcCache = resolveCache(cli, scan.rootDir)
    const { proved, findings, cancelled } = await proveCandidateMachines(machineCandidates, {
      rootDir: scan.rootDir,
      isSingleFile,
      target,
      ...(cli.timeout !== undefined ? { timeoutMs: cli.timeout } : {}),
      ...(vcCache ? { vcCache } : {}),
      ...(cli.seed !== undefined ? { seed: cli.seed } : {}),
      signal: deadline.signal,
      callerSignal,
    })
    if (cancelled) return EXIT_CANCELLED
    const contracts = await proveContractCandidates(contractCandidates, {
      rootDir: scan.rootDir,
      isSingleFile,
      target,
      ...(cli.timeout !== undefined ? { timeoutMs: cli.timeout } : {}),
      ...(vcCache ? { vcCache } : {}),
      signal: deadline.signal,
    })
    proved.push(...contracts.proved)
    findings.push(...contracts.findings)
    if (machineCandidates.length === 0 && contractCandidates.length === 0) {
      findings.push({ severity: "inconclusive", code: "prove/no-machines", location: target, message: "No flat-export UI machines or contract-bearing modules found." })
    }
    const receipt = createReceipt({ target, proved, findings, engine: "bayleaf" })
    const exitCode = exitCodeForReceipt(
      receipt.passed,
      receipt.inconclusive,
      isStrict(cli),
      callerSignal.aborted,
      findings.filter((f) => f.severity === "warning").length,
      cli.maxWarnings
    )
    const scannedFiles = new Set([...machineCandidates, ...contractCandidates]).size
    await emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs, baseDir: scan.rootDir, scannedFiles })
    return exitCode
  } finally {
    deadline.cleanup()
  }
}
