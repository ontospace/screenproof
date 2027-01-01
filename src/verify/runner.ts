// Project verification runner using out-of-repo default VC cache, AbortSignal, and Gradual Ladder checks.
import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, mkdirSync, readdirSync, readFileSync, renameSync, writeFileSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import { selectGradualLevel } from "../machine-rules"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../receipt"
import type { Statechart } from "../statechart/types"
import { verifyStatechart } from "../statechart/verify"
import type { SharedAstCache } from "./ast-utils"
import { loadTypeScript } from "./ast-utils"
import { createVcCache, resolveDefaultVcCacheDir, type VcCache } from "./cache"
import { proveUiMachineSource } from "./core"
import { checkLemmaScriptSubset, isTautologicalInvariantSource } from "./harness"
import { auditJsxDirectory, type JsxAuditOptions } from "./jsx-audit"
import { PoolAbortedError, runPool } from "./pool"
import { findExecutableOnPath } from "./smt"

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
  /** Optional shared AST cache forwarded into `auditJsxDirectory`. */
  readonly astCache?: SharedAstCache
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

const cachedBins = new Map<string, string | null>()
const cachedBinVersions = new Map<string, string>()

const findBin = (name: string): string | undefined => {
  if (cachedBins.has(name)) return cachedBins.get(name) ?? undefined
  const hit = findExecutableOnPath(name)
  cachedBins.set(name, hit ?? null)
  return hit
}

const getToolVersion = (bin: string): string => {
  const prev = cachedBinVersions.get(bin)
  if (prev !== undefined) return prev
  const res = spawnSync(bin, ["--version"], { encoding: "utf8", timeout: 3000 })
  const ver = res.status === 0 ? res.stdout.trim() : "unknown"
  cachedBinVersions.set(bin, ver)
  return ver
}

const hashKey = (parts: readonly string[]): string => {
  const hash = createHash("sha256")
  for (const part of parts) hash.update(part).update("\0")
  return hash.digest("hex")
}

const trySmtProof = (modulePath: string, cacheDir: string | undefined): { status: "proved" | "failed" | "inconclusive" | "unavailable"; detail: string } => {
  const bayleaf = findBin("bayleaf")
  if (!bayleaf) {
    return { status: "unavailable", detail: "bayleaf CLI not found on PATH." }
  }
  const source = readFileSync(modulePath, "utf8")
  const key = hashKey([getToolVersion(bayleaf), source])
  const cacheFile = cacheDir !== undefined ? join(cacheDir, `${key}.json`) : undefined
  if (cacheFile !== undefined && existsSync(cacheFile)) {
    try {
      const parsed = JSON.parse(readFileSync(cacheFile, "utf8")) as { status?: string; detail?: string }
      if ((parsed.status === "proved" || parsed.status === "failed" || parsed.status === "inconclusive") && typeof parsed.detail === "string") {
        return { status: parsed.status, detail: parsed.detail }
      }
    } catch {
      // Corrupt cache entry; recompute below.
    }
  }
  const here = dirname(fileURLToPath(import.meta.url))
  const distCli = resolve(here, "../bin/screenproof.mjs")
  const cliPath = existsSync(distCli) ? distCli : resolve(here, "../bin/screenproof.ts")
  const res = spawnSync(process.execPath, [cliPath, "prove", modulePath, "--json"], { encoding: "utf8", timeout: 30_000 })
  const result: { status: "proved" | "failed" | "inconclusive"; detail: string } =
    res.status === 0
      ? { status: "proved", detail: "Verified with Screenproof native TS-to-Dafny + Bayleaf." }
      : res.status === 3
        ? { status: "inconclusive", detail: "Bayleaf solver timed out or returned inconclusive." }
        : { status: "failed", detail: (res.stderr || res.stdout || "Verification failed.").trim().slice(0, 300) }
  if (cacheDir !== undefined && cacheFile !== undefined) {
    mkdirSync(cacheDir, { recursive: true })
    const tmp = join(cacheDir, `.${key}.${process.pid}.${Date.now()}.tmp`)
    writeFileSync(tmp, JSON.stringify(result), "utf8")
    renameSync(tmp, cacheFile)
  }
  return result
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

const SKIP_PARSE_DIRS = new Set(["node_modules", "dist", ".git", ".screenproof-cache", ".cache", ".next", "build", "out", "coverage", ".turbo"])
const TS_PARSE_EXT_RE = /\.[cm]?[jt]sx?$/

const collectTsFiles = (root: string, dir: string, out: string[]): void => {
  let entries: import("node:fs").Dirent[]
  try {
    entries = readdirSync(dir, { withFileTypes: true })
  } catch {
    return
  }
  for (const entry of entries) {
    if (entry.isDirectory()) {
      if (!SKIP_PARSE_DIRS.has(entry.name)) collectTsFiles(root, join(dir, entry.name), out)
    } else if (entry.isFile() && TS_PARSE_EXT_RE.test(entry.name)) {
      out.push(join(dir, entry.name))
    }
  }
}

const checkParseDiagnostics = async (dir: string, explicitMachines: readonly string[] | undefined, findings: ReceiptFinding[]): Promise<boolean> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return false
  const files: string[] = []
  if (existsSync(dir)) collectTsFiles(dir, dir, files)
  for (const m of explicitMachines ?? []) {
    const abs = resolve(dir, m)
    if (!files.includes(abs) && existsSync(abs)) files.push(abs)
  }
  let foundError = false
  for (const abs of files) {
    let source: string
    try {
      source = readFileSync(abs, "utf8")
    } catch {
      continue
    }
    const kind = abs.endsWith(".tsx") || abs.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    const sf = ts.createSourceFile(abs, source, ts.ScriptTarget.ES2024, true, kind)
    const parseDiags = (sf as { readonly parseDiagnostics?: readonly import("typescript").DiagnosticWithLocation[] }).parseDiagnostics ?? []
    if (parseDiags.length === 0) continue
    foundError = true
    const first = parseDiags[0]!
    const line = sf.getLineAndCharacterOfPosition(first.start ?? 0).line + 1
    const rel = relative(dir, abs) || abs
    findings.push({
      severity: "inconclusive",
      code: "core/parse-error",
      location: `${rel}:${line}`,
      message: ts.flattenDiagnosticMessageText(first.messageText, " "),
      level: "ast-pattern",
    })
  }
  return foundError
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
        level: "model-checked",
        detail: `${report.reachableNodes.length} reachable state(s).`,
      })
    }
    for (const f of report.findings) {
      findings.push({ severity: f.severity, code: f.code, location: f.nodeId, message: f.message })
    }
  }

  if (await checkParseDiagnostics(dir, options.machines, findings)) {
    inconclusive = true
  }

  const astCache = options.astCache ?? options.jsx?.astCache
  const jsxReport = await auditJsxDirectory(dir, astCache !== undefined ? { ...options.jsx, astCache } : options.jsx)
  if (jsxReport.ok && jsxReport.filesScanned > 0 && !inconclusive) {
    proved.push({
      subject: "jsx-audit",
      property: "Native interactive controls, no dangerous HTML/JS URLs, import reachability",
      level: "ast-pattern",
      detail: `${jsxReport.filesScanned} file(s) scanned.`,
    })
  }
  for (const issue of jsxReport.issues) {
    const severity = options.strict === true && issue.severity === "warning" ? "error" : issue.severity
    const location = issue.line !== undefined ? `${issue.file}:${issue.line}` : issue.file
    findings.push({
      severity,
      code: issue.code,
      location,
      message: issue.message,
      ...(issue.level !== undefined ? { level: issue.level } : {}),
    })
  }

  const machineCache = options.cache ?? (cacheDir !== undefined ? createVcCache({ diskDir: cacheDir }) : undefined)
  let machineAborted = false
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
        ...(machineCache !== undefined ? { cache: machineCache } : {}),
        signal: sig,
      })
      return { kind: "smt" as const, machineFile, smt }
    },
    ...(options.signal !== undefined ? [{ signal: options.signal }] : [{}])
  ).catch((err: unknown) => {
    if (err instanceof PoolAbortedError || options.signal?.aborted) {
      machineAborted = true
      return []
    }
    throw err
  })
  if (machineAborted) {
    inconclusive = true
    findings.push({ severity: "inconclusive", code: "cap/max-duration", location: options.dir, message: "Machine verification aborted before completion." })
  }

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
      proved.push({ subject: machineFile, property: "Invariant preservation", level: "smt-proved", detail: `Proved (${smt.backendUsed ?? "auto"}).` })
    } else if (smt.status === "refuted" || smt.status === "vacuous") {
      findings.push({ severity: "error", code: "machine-verification", location: machineFile, message: smt.reason ?? `Proof ${smt.status}.` })
    } else {
      const reason = smt.reason ?? smt.status
      if (smt.status === "timeout") {
        inconclusive = true
        findings.push({ severity: "inconclusive", code: "smt-inconclusive", location: machineFile, message: reason })
      }
      trustBoundary.push({
        surface: `machine:${machineFile}`,
        reason,
        mitigation: "Run fuzzUiMachine for property checking or remove unsupported JS constructs for SMT proof.",
      })
    }
  }

  const receipt = createReceipt({ target: options.dir, proved, trustBoundary, findings })
  return { receipt, inconclusive }
}
