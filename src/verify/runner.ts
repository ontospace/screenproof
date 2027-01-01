// Project verification runner using out-of-repo default VC cache, AbortSignal, and Gradual Ladder checks.
import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, mkdirSync, readdirSync, readFileSync, renameSync, writeFileSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import { ALWAYS_SKIP_DIRS, SKIP_FILE_RE, isMinifiedOrEmscriptenPublicAsset } from "../bin/fs-scan"
import { getCliVersion } from "../bin/cli-args"
import { selectGradualLevel } from "../machine-rules"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../receipt"
import { checkDeclaredChart, type DeclaredChart } from "../check/statechart/report"
import type { SharedAstCache } from "./ast-utils"
import { syntax } from "../standard/syntax"
import { findBayleafBinary, getBayleafVersion } from "./bayleaf"
import { createVcCache, resolveDefaultVcCacheDir, type VcCache } from "./cache"
import { proveUiMachineSource } from "./core"
import { checkLemmaScriptSubset, isTautologicalInvariantSource, isUiMachineSource } from "./harness"
import type { JsxAuditOptions } from "./jsx-audit"
import { PoolAbortedError, runPool } from "./pool"
import { findExecutableOnPath } from "./smt"
import { DEFAULT_SOLVER_TIMEOUT_MS } from "./timeouts"

/** Options controlling `verifyProject`. */
export interface VerifyProjectOptions {
  /** Root frontend directory to audit. */
  readonly dir: string
  /** Optional statechart definition to verify alongside the project. */
  readonly statechart?: DeclaredChart
  readonly maxStates?: number
  /** Optional explicit UI machine file paths to verify on the Gradual Ladder. */
  readonly machines?: readonly string[]
  /** JSX audit configuration. */
  readonly jsx?: JsxAuditOptions
  /** Restrict source reports while preserving the module graph. */
  readonly onlyFiles?: ReadonlySet<string>
  readonly capHit?: "max-files" | "max-duration"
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
  if (bin.endsWith(".mjs")) return getBayleafVersion(bin)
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

/** Build a versioned cache key for `verifyMachineFile` SMT results. */
export const buildMachineProofCacheKey = (input: {
  readonly screenproofVersion: string
  readonly cliVersion: string
  readonly bayleafVersion: string
  readonly toolVersion: string
  readonly source: string
}): string => hashKey(["trySmtProof-v2", input.screenproofVersion, input.cliVersion, input.bayleafVersion, input.toolVersion, input.source])

type SmtProofOutcome = { readonly status: "proved" | "failed" | "inconclusive"; readonly detail: string; readonly cacheable: boolean }

interface ProveJsonReceipt {
  readonly passed?: unknown
  readonly inconclusive?: unknown
  readonly proved?: unknown
  readonly findings?: unknown
}

const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)

/** Strictly parse child `screenproof prove --json` output without treating exit 0 as proved. */
export const parseProveJsonResult = (
  stdout: string,
  stderr: string,
  exitStatus: number | null,
  modulePath: string,
  spawnError?: Error,
  spawnSignal?: string | null
): SmtProofOutcome => {
  if (spawnError !== undefined || (spawnSignal !== undefined && spawnSignal !== null)) {
    const why = spawnError?.message ?? `terminated by signal ${spawnSignal}`
    return { status: "inconclusive", detail: `screenproof prove did not complete: ${why}.`, cacheable: false }
  }
  if (exitStatus === 3) {
    return { status: "inconclusive", detail: "Bayleaf solver timed out or returned inconclusive.", cacheable: false }
  }
  let raw: unknown
  try {
    raw = JSON.parse(stdout)
  } catch {
    return { status: "inconclusive", detail: "Unparseable JSON output from screenproof prove.", cacheable: false }
  }
  if (!isRecord(raw)) {
    return { status: "inconclusive", detail: "Unexpected JSON receipt shape from screenproof prove.", cacheable: false }
  }
  const parsed = raw as ProveJsonReceipt
  if (typeof parsed.passed !== "boolean" || typeof parsed.inconclusive !== "boolean" || !Array.isArray(parsed.proved) || !Array.isArray(parsed.findings)) {
    return { status: "inconclusive", detail: "Incomplete JSON receipt from screenproof prove.", cacheable: false }
  }
  for (const item of parsed.findings) {
    if (!isRecord(item)) return { status: "inconclusive", detail: "Malformed finding entry from screenproof prove.", cacheable: false }
    if (item.severity === "error") {
      return { status: "failed", detail: typeof item.message === "string" && item.message.length > 0 ? item.message : "Verification failed.", cacheable: true }
    }
  }
  for (const item of parsed.findings) {
    if (isRecord(item) && item.severity === "inconclusive") {
      return { status: "inconclusive", detail: typeof item.message === "string" && item.message.length > 0 ? item.message : "Verification inconclusive.", cacheable: true }
    }
  }
  if (!parsed.passed) return { status: "failed", detail: (stderr || "Verification failed.").trim().slice(0, 300), cacheable: true }
  if (parsed.inconclusive) return { status: "inconclusive", detail: "screenproof prove returned inconclusive=true.", cacheable: true }
  if (exitStatus !== 0) return { status: "failed", detail: (stderr || stdout || "Verification failed.").trim().slice(0, 300), cacheable: true }
  const targetAbs = resolve(modulePath)
  const matched = parsed.proved.find(
    (entry): entry is Record<string, unknown> =>
      isRecord(entry) && entry.level === "smt-proved" && typeof entry.subject === "string" && (entry.subject === modulePath || resolve(entry.subject) === targetAbs)
  )
  if (!matched) {
    return { status: "inconclusive", detail: "No matching smt-proved machine claim returned by screenproof prove.", cacheable: true }
  }
  const detail = typeof matched.detail === "string" && matched.detail.length > 0 ? matched.detail : "Verified with Screenproof native TS-to-Dafny + Bayleaf."
  return { status: "proved", detail, cacheable: true }
}

const trySmtProof = (modulePath: string, cacheDir: string | undefined): { status: "proved" | "failed" | "inconclusive" | "unavailable"; detail: string } => {
  const bayleaf = findBin("bayleaf") ?? findBayleafBinary()
  if (!bayleaf) {
    return { status: "unavailable", detail: "bayleaf CLI not found on PATH." }
  }
  const here = dirname(fileURLToPath(import.meta.url))
  const distCli = resolve(here, "../bin/screenproof.mjs")
  const cliPath = existsSync(distCli) ? distCli : resolve(here, "../bin/screenproof.ts")
  const source = readFileSync(modulePath, "utf8")
  const key = buildMachineProofCacheKey({
    screenproofVersion: getCliVersion(),
    cliVersion: cliPath,
    bayleafVersion: getBayleafVersion(bayleaf),
    toolVersion: getToolVersion(bayleaf),
    source,
  })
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
  const res = spawnSync(process.execPath, [cliPath, "prove", modulePath, "--json"], { encoding: "utf8", timeout: DEFAULT_SOLVER_TIMEOUT_MS })
  const outcome = parseProveJsonResult(res.stdout ?? "", res.stderr ?? "", res.status, modulePath, res.error, res.signal)
  const result = { status: outcome.status, detail: outcome.detail }
  if (outcome.cacheable && cacheDir !== undefined && cacheFile !== undefined) {
    mkdirSync(cacheDir, { recursive: true })
    const tmp = join(cacheDir, `.${key}.${process.pid}.${Date.now()}.tmp`)
    writeFileSync(tmp, JSON.stringify(result), "utf8")
    renameSync(tmp, cacheFile)
  }
  return result
}

const checkMachinePreconditions = (modulePath: string, source: string): MachineVerificationResult | undefined => {
  if (isTautologicalInvariantSource(source)) {
    return {
      file: modulePath,
      level: "unverified",
      reason: "Invariant trivially returns true (tautology rejected).",
      ok: false,
      inconclusive: false,
    }
  }
  if (!isUiMachineSource(source)) {
    return {
      file: modulePath,
      level: "unverified",
      reason: "Source does not export flat UI machine functions (init, update, invariant).",
      ok: false,
      inconclusive: true,
    }
  }
  const subset = checkLemmaScriptSubset(source)
  if (!subset.compatible) {
    const first = subset.unsupported[0]!
    return {
      file: modulePath,
      level: "unverified",
      reason: `Unsupported construct ${first.construct} at line ${first.line}: ${first.hint} Use fuzzUiMachine for Level B property checking.`,
      ok: false,
      inconclusive: true,
    }
  }
  return undefined
}

/** Verify one flat-export UI machine file using the Gradual Verification Ladder. */
export const verifyMachineFile = (modulePath: string, options: { readonly cacheDir?: string; readonly skipSmt?: boolean }): MachineVerificationResult => {
  const source = readFileSync(modulePath, "utf8")
  const pre = checkMachinePreconditions(modulePath, source)
  if (pre !== undefined) return pre
  if (options.skipSmt === true) {
    return {
      file: modulePath,
      level: "unverified",
      reason: "SMT skipped; module is in LemmaScript subset and was not proved or runtime-monitored.",
      ok: false,
      inconclusive: true,
    }
  }
  const smt = trySmtProof(modulePath, options.cacheDir)
  if (smt.status === "proved") {
    return { file: modulePath, level: "smt-proved", reason: smt.detail, ok: true, inconclusive: false }
  }
  if (smt.status === "inconclusive") {
    return { file: modulePath, level: "unverified", reason: smt.detail, ok: false, inconclusive: true }
  }
  if (smt.status === "failed") {
    return { file: modulePath, level: "unverified", reason: smt.detail, ok: false, inconclusive: false }
  }
  return {
    file: modulePath,
    level: "unverified",
    reason: smt.detail,
    ok: false,
    inconclusive: true,
  }
}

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
      if (!ALWAYS_SKIP_DIRS.has(entry.name) && (!entry.name.startsWith(".") || entry.name === ".github")) collectTsFiles(root, join(dir, entry.name), out)
    } else if (entry.isFile() && TS_PARSE_EXT_RE.test(entry.name) && !SKIP_FILE_RE.test(entry.name)) {
      const abs = join(dir, entry.name)
      const rel = relative(root, abs).replaceAll("\\", "/")
      if (!isMinifiedOrEmscriptenPublicAsset(abs, rel)) out.push(abs)
    }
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
    const report = checkDeclaredChart(options.statechart, options.maxStates)
    inconclusive ||= report.inconclusive
    if (report.ok) {
      proved.push({
        subject: `statechart:${options.statechart.id}`,
        property: "Reachability, dead-end freedom, action completeness, and error recovery",
        level: "model-checked",
        detail: `${report.reachableNodes.length} reachable state(s), ${report.temporal?.checkedCount ?? 0} declared temporal properties.`,
      })
    }
    for (const f of report.findings) {
      findings.push({
        severity: f.severity,
        code: f.code,
        location: f.nodeId,
        message: f.message,
        level: f.severity === "inconclusive" || report.configurationCount === 0 ? "unverified" : "model-checked",
        ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
      })
    }
  }

  const astCache = options.astCache ?? options.jsx?.astCache
  const selected: string[] = []
  if (options.jsx?.files) selected.push(...options.jsx.files)
  else if (existsSync(dir)) {
    const found: string[] = []
    collectTsFiles(dir, dir, found)
    selected.push(...found.map((path) => relative(dir, path).replaceAll("\\", "/")))
  }
  const machines = new Set<string>()
  for (const file of options.machines ?? []) {
    const path = relative(dir, resolve(dir, file)).replaceAll("\\", "/")
    if (!selected.includes(path)) {
      machines.add(path)
      selected.push(path)
    }
  }
  const readFile = (path: string) => {
    if (options.jsx?.readFile && !machines.has(path)) return options.jsx.readFile(path)
    try {
      return readFileSync(resolve(dir, path), "utf8")
    } catch {
      return undefined
    }
  }
  const syntaxReport = await syntax.inspect({
    project: { rootDir: dir, files: selected, readFile },
    ...(options.jsx ? { jsx: options.jsx } : {}),
    ...(options.jsx?.enabledRuleIds ? { enabledRuleIds: options.jsx.enabledRuleIds } : {}),
    ...(options.signal ? { signal: options.signal } : {}),
    ...(options.onlyFiles ? { onlyFiles: options.onlyFiles } : {}),
    ...(options.capHit ? { capHit: options.capHit } : {}),
    skipSmt: options.jsx?.skipSmt ?? options.skipSmt ?? false,
    ...(astCache ? { astCache } : {}),
  })
  for (const issue of syntaxReport.findings) {
    if (issue.severity === "inconclusive") inconclusive = true
    findings.push(options.strict && issue.severity === "warning" ? { ...issue, severity: "error" } : issue)
  }
  proved.push(...syntaxReport.proved)
  trustBoundary.push(...syntaxReport.trustBoundary)

  const machineCache = options.cache ?? (cacheDir !== undefined ? createVcCache({ diskDir: cacheDir }) : undefined)
  let machineAborted = false
  let explicitMachineFailures = 0
  const machineResults = await runPool(
    options.machines ?? [],
    async (machineFile, _idx, sig) => {
      const absMachine = resolve(dir, machineFile)
      if (!existsSync(absMachine)) {
        return { kind: "missing" as const, machineFile }
      }
      const source = readFileSync(absMachine, "utf8")
      if (options.skipSmt) {
        const base = verifyMachineFile(absMachine, { ...(cacheDir !== undefined ? { cacheDir } : {}), skipSmt: true })
        return { kind: "skipped" as const, machineFile, base }
      }
      const pre = checkMachinePreconditions(absMachine, source)
      if (pre !== undefined) {
        return { kind: "base" as const, machineFile, base: pre }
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
    explicitMachineFailures += 1
    findings.push({ severity: "inconclusive", code: "cap/max-duration", location: options.dir, message: "Machine verification aborted before completion." })
  }

  for (const item of machineResults) {
    if (item.kind === "missing") {
      inconclusive = true
      explicitMachineFailures += 1
      findings.push({ severity: "error", code: "machine-verification", location: item.machineFile, message: "Requested machine file not found." })
      continue
    }
    if (item.kind === "skipped" || item.kind === "base") {
      const { machineFile, base } = item
      if (base.inconclusive) inconclusive = true
      if (item.kind === "base" || !base.inconclusive || options.strict === true) explicitMachineFailures += 1
      findings.push({
        severity: base.inconclusive ? "inconclusive" : "error",
        code: base.inconclusive ? "smt-inconclusive" : "machine-verification",
        location: machineFile,
        message: base.reason,
      })
      trustBoundary.push({
        surface: `machine:${machineFile}`,
        reason: base.reason,
        mitigation: "Run fuzzUiMachine for property checking or remove unsupported JS constructs for SMT proof.",
      })
      continue
    }
    const { machineFile, smt } = item
    if (smt.ok && smt.level === "smt-proved") {
      proved.push({ subject: machineFile, property: "Invariant preservation", level: "smt-proved", detail: `Proved (${smt.backendUsed ?? "auto"}).` })
    } else if (smt.status === "refuted" || smt.status === "vacuous") {
      explicitMachineFailures += 1
      findings.push({ severity: "error", code: "machine-verification", location: machineFile, message: smt.reason ?? `Proof ${smt.status}.` })
    } else {
      const reason = smt.reason ?? smt.status
      inconclusive = true
      explicitMachineFailures += 1
      findings.push({ severity: "inconclusive", code: "smt-inconclusive", location: machineFile, message: reason })
      trustBoundary.push({
        surface: `machine:${machineFile}`,
        reason,
        mitigation: "Run fuzzUiMachine for property checking or remove unsupported JS constructs for SMT proof.",
      })
    }
  }

  const receipt = createReceipt({
    target: options.dir,
    proved,
    trustBoundary,
    findings,
    ...(explicitMachineFailures > 0 ? { failedCheckCount: explicitMachineFailures } : {}),
  })
  return { receipt, inconclusive }
}
