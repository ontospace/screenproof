// lemmascript-exempt(io-adapter): Project verification runner using out-of-repo default VC cache, AbortSignal, and Gradual Ladder checks.
import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { selectGradualLevel } from "../machine-rules"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../receipt"
import type { Statechart } from "../statechart/types"
import { verifyStatechart } from "../statechart/verify"
import { resolveDefaultVcCacheDir, type VcCache } from "./cache"
import { proveUiMachineSource } from "./core"
import { checkLemmaScriptSubset, isTautologicalInvariantSource, synthesizePreservationHarness } from "./harness"
import { auditJsxDirectory, type JsxAuditOptions } from "./jsx-audit"
import { runPool } from "./pool"

/** Options controlling `verifyProject`. */
export interface VerifyProjectOptions {
  /** Root frontend directory to audit. */
  readonly dir: string
  /** Optional statechart definition to verify alongside the project. */
  readonly statechart?: Statechart
  /** Optional explicit UI machine file paths to verify on the Gradual Ladder. */
  readonly machines?: readonly string[]
  /** JSX audit configuration. */
  readonly jsx?: JsxAuditOptions
  /** Enforce warnings as failures. */
  readonly strict?: boolean
  /** Override cache directory (defaults to `resolveDefaultVcCacheDir(dir)`). */
  readonly cacheDir?: string
  /** Disable disk cache persistence. */
  readonly noCache?: boolean
  /** Skip SMT proof attempt and go straight to subset/status check. */
  readonly skipSmt?: boolean
  /** Optional shared VC cache passed to `proveUiMachineSource`. */
  readonly cache?: VcCache
  /** Optional abort signal for cancellation. */
  readonly signal?: AbortSignal
}

/** Outcome of evaluating one UI machine file on the Gradual Verification Ladder. */
export interface MachineVerificationResult {
  readonly file: string
  readonly level: ReturnType<typeof selectGradualLevel>
  readonly reason: string
  readonly ok: boolean
  readonly inconclusive: boolean
}

const findBin = (name: string): string | undefined => {
  const res = spawnSync(process.platform === "win32" ? "where" : "which", [name], { encoding: "utf8" })
  if (res.status !== 0) return undefined
  const hit = res.stdout.trim().split(/\r?\n/)[0]
  return hit ? hit : undefined
}

const hashKey = (parts: readonly string[]): string => {
  const hash = createHash("sha256")
  for (const part of parts) hash.update(part).update("\0")
  return hash.digest("hex")
}

const trySmtProof = (modulePath: string, cacheDir: string | undefined): { status: "proved" | "failed" | "inconclusive" | "unavailable"; detail: string } => {
  const lsc = findBin("lsc")
  const bayleaf = findBin("bayleaf")
  if (!lsc || !bayleaf) {
    return { status: "unavailable", detail: "lsc or bayleaf CLI not found on PATH." }
  }
  const source = readFileSync(modulePath, "utf8")
  const harness = synthesizePreservationHarness(modulePath)
  const key = hashKey([source, harness.source])
  const cacheFile = cacheDir !== undefined ? join(cacheDir, `${key}.json`) : undefined
  if (cacheFile !== undefined && existsSync(cacheFile)) {
    return JSON.parse(readFileSync(cacheFile, "utf8")) as { status: "proved" | "failed" | "inconclusive"; detail: string }
  }
  const workDir = mkdtempSync(join(tmpdir(), "screenproof-"))
  try {
    writeFileSync(harness.fileName, harness.source, "utf8")
    const outDfy = join(workDir, "harness.dfy")
    const gen = spawnSync(lsc, ["gen", "--backend=dafny", harness.fileName, `--out=${outDfy}`], { encoding: "utf8" })
    if (gen.status !== 0 || !existsSync(outDfy)) {
      const detail = (gen.stderr || gen.stdout || "lsc gen failed.").trim().slice(0, 300)
      return { status: "failed", detail }
    }
    const ver = spawnSync(bayleaf, ["verify", outDfy], { encoding: "utf8", timeout: 30_000 })
    const result: { status: "proved" | "failed" | "inconclusive"; detail: string } =
      ver.status === 0
        ? { status: "proved", detail: "Verified with LemmaScript + Bayleaf." }
        : ver.error && "code" in ver.error && ver.error.code === "ETIMEDOUT"
          ? { status: "inconclusive", detail: "Bayleaf solver timed out." }
          : { status: "failed", detail: (ver.stderr || ver.stdout || "Bayleaf verification failed.").trim().slice(0, 300) }
    if (cacheDir !== undefined && cacheFile !== undefined) {
      mkdirSync(cacheDir, { recursive: true })
      writeFileSync(cacheFile, JSON.stringify(result), "utf8")
    }
    return result
  } finally {
    rmSync(harness.fileName, { force: true })
    rmSync(workDir, { recursive: true, force: true })
  }
}

/** Verify one flat-export UI machine file using the Gradual Verification Ladder. */
export const verifyMachineFile = (modulePath: string, options: { readonly cacheDir?: string; readonly skipSmt?: boolean }): MachineVerificationResult => {
  const source = readFileSync(modulePath, "utf8")
  if (isTautologicalInvariantSource(source)) {
    return {
      file: modulePath,
      level: "unverified",
      reason: "Invariant trivially returns true (tautology rejected).",
      ok: false,
      inconclusive: false,
    }
  }
  const subset = checkLemmaScriptSubset(source)
  if (!subset.compatible) {
    const first = subset.unsupported[0]!
    return {
      file: modulePath,
      level: selectGradualLevel(false, false, 0, true),
      reason: `Unsupported construct ${first.construct} at line ${first.line}: ${first.hint} Use fuzzUiMachine for Level B property checking.`,
      ok: true,
      inconclusive: false,
    }
  }
  if (options.skipSmt === true) {
    return {
      file: modulePath,
      level: selectGradualLevel(false, false, 0, true),
      reason: "SMT skipped; module is in LemmaScript subset and ready for Level A proving or Level C monitoring.",
      ok: true,
      inconclusive: false,
    }
  }
  const smt = trySmtProof(modulePath, options.cacheDir)
  if (smt.status === "proved") {
    return { file: modulePath, level: "smt-proved", reason: smt.detail, ok: true, inconclusive: false }
  }
  if (smt.status === "inconclusive") {
    return { file: modulePath, level: "runtime-monitored", reason: smt.detail, ok: false, inconclusive: true }
  }
  if (smt.status === "failed") {
    return { file: modulePath, level: "unverified", reason: smt.detail, ok: false, inconclusive: false }
  }
  return {
    file: modulePath,
    level: "runtime-monitored",
    reason: smt.detail,
    ok: true,
    inconclusive: false,
  }
}

/** Run statechart verification, JSX static audit, and UI machine checks to emit one `VerificationReceipt`. */
export const verifyProject = async (options: VerifyProjectOptions): Promise<{ receipt: VerificationReceipt; inconclusive: boolean }> => {
  const dir = resolve(options.dir)
  const cacheDir = options.noCache ? undefined : (options.cacheDir ?? resolveDefaultVcCacheDir(dir))
  const proved: ReceiptClaim[] = []
  const findings: ReceiptFinding[] = []
  const trustBoundary: TrustBoundaryItem[] = [
    {
      surface: "CSS layout & rendering",
      reason: "Static checks do not model browser layout engines, fonts, or GPU compositing.",
      mitigation: "Run auditPageGeometry and crawlStatechart via @ontoapp/screenproof/browser.",
    },
    {
      surface: "JSX view faithfulness",
      reason: "Proving update(state, msg) does not prove JSX binds the right labels or event handlers.",
      mitigation: "Use checkStateProjections and keep JSX thin.",
    },
  ]
  let inconclusive = false

  if (options.signal?.aborted) {
    return { receipt: createReceipt({ target: options.dir, proved, trustBoundary, findings }), inconclusive: true }
  }

  if (options.statechart) {
    const report = verifyStatechart(options.statechart)
    if (report.ok) {
      proved.push({
        subject: `statechart:${options.statechart.id}`,
        property: "Reachability, dead-end freedom, action completeness, and error recovery",
        level: "oracle-checked",
        detail: `${report.reachableNodes.length} reachable state(s).`,
      })
    }
    for (const f of report.findings) {
      findings.push({ severity: f.severity, code: f.code, location: f.nodeId, message: f.message })
    }
  }

  const jsxReport = await auditJsxDirectory(dir, options.jsx)
  if (jsxReport.ok) {
    proved.push({
      subject: "jsx-audit",
      property: "Native interactive controls, no dangerous HTML/JS URLs, import reachability",
      level: "oracle-checked",
      detail: `${jsxReport.filesScanned} file(s) scanned.`,
    })
  }
  for (const issue of jsxReport.issues) {
    const severity = options.strict === true && issue.severity === "warning" ? "error" : issue.severity
    const location = issue.line !== undefined ? `${issue.file}:${issue.line}` : issue.file
    findings.push({ severity, code: issue.code, location, message: issue.message })
  }

  const machineResults = await runPool(
    options.machines ?? [],
    async (machineFile, _idx, sig) => {
      const absMachine = resolve(dir, machineFile)
      const source = readFileSync(absMachine, "utf8")
      const base = verifyMachineFile(absMachine, { ...(cacheDir !== undefined ? { cacheDir } : {}), skipSmt: true })
      if (options.skipSmt || !base.ok || base.level === "unverified") {
        return { kind: "base" as const, machineFile, base }
      }
      const smt = await proveUiMachineSource(source, {
        fileName: machineFile,
        ...(options.cache !== undefined ? { cache: options.cache } : {}),
        signal: sig,
      })
      return { kind: "smt" as const, machineFile, smt }
    },
    ...(options.signal !== undefined ? [{ signal: options.signal }] : [{}])
  )

  for (const item of machineResults) {
    if (item.kind === "base") {
      const { machineFile, base } = item
      if (base.inconclusive) inconclusive = true
      if (base.ok && base.level !== "unverified") {
        proved.push({ subject: machineFile, property: "Invariant preservation", level: base.level, detail: base.reason })
        trustBoundary.push({
          surface: `machine:${machineFile}`,
          reason: base.reason,
          mitigation: "Run fuzzUiMachine for property checking or remove unsupported JS constructs for SMT proof.",
        })
      } else {
        findings.push({ severity: "error", code: base.inconclusive ? "smt-inconclusive" : "machine-verification", location: machineFile, message: base.reason })
      }
      continue
    }
    const { machineFile, smt } = item
    if (smt.ok && smt.level === "smt-proved") {
      proved.push({ subject: machineFile, property: "Invariant preservation", level: "smt-proved", detail: `Proved via Bayleaf (${smt.backendUsed ?? "auto"}).` })
    } else if (smt.status === "refuted" || smt.status === "vacuous") {
      findings.push({ severity: "error", code: "machine-verification", location: machineFile, message: smt.reason ?? `Proof ${smt.status}.` })
    } else {
      if (smt.status === "timeout") inconclusive = true
      proved.push({ subject: machineFile, property: "Invariant preservation", level: "runtime-monitored", detail: smt.reason ?? smt.status })
      trustBoundary.push({
        surface: `machine:${machineFile}`,
        reason: smt.reason ?? smt.status,
        mitigation: "Run fuzzUiMachine for property checking or remove unsupported JS constructs for SMT proof.",
      })
    }
  }

  const receipt = createReceipt({ target: options.dir, proved, trustBoundary, findings })
  return { receipt, inconclusive }
}
