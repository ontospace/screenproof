// Uniform framework drift checker reading specs/frameworks/versions.json to verify upstream npm versions, Dafny kernels, and conformance tests.
import { spawnSync } from "node:child_process"
import { existsSync, readFileSync } from "node:fs"
import { join, resolve } from "node:path"

interface FrameworkManifestEntry {
  readonly packages: readonly string[]
  readonly verifiedVersions: Readonly<Record<string, string>>
  readonly peerRanges: Readonly<Record<string, string>>
  readonly specDir: string
  readonly modules: readonly string[]
  readonly conformanceTestCommand: string
}

interface FrameworkManifest {
  readonly schemaVersion: number
  readonly frameworks: Readonly<Record<string, FrameworkManifestEntry>>
}

export type DriftStatus = "ok" | "drifted" | "skipped-offline" | "fetch-error"

export interface VersionDriftEntry {
  readonly framework: string
  readonly package: string
  readonly verifiedVersion: string
  readonly latestVersion: string | null
  readonly status: DriftStatus | "error" | "unavailable"
  readonly drifted: boolean
  readonly reason?: string
}

interface SpecModuleReport {
  readonly framework: string
  readonly module: string
  readonly path: string
  readonly status: "verified" | "failed" | "vacuous" | "missing" | "skipped-no-bayleaf"
  readonly assertionCount: number
  readonly reason?: string
}

export interface SpecReport {
  readonly ok: boolean
  readonly strict: boolean
  readonly bayleafAvailable: boolean
  readonly bayleafPath: string | null
  readonly summary: {
    readonly total: number
    readonly verified: number
    readonly failed: number
    readonly vacuous: number
    readonly missing: number
    readonly skippedNoBayleaf: number
  }
  readonly results: readonly SpecModuleReport[]
}

export interface TestResultEntry {
  readonly framework: string
  readonly command: string
  readonly ok: boolean
  readonly exitCode: number
  readonly cached: boolean
  readonly output: string
}

interface DriftReport {
  readonly ok: boolean
  readonly strict: boolean
  readonly offline: boolean
  readonly frameworks: readonly string[]
  readonly versionDrift: readonly VersionDriftEntry[]
  readonly specReport: SpecReport
  readonly testResults?: readonly TestResultEntry[]
}

interface CliOptions {
  readonly framework?: string
  readonly offline: boolean
  readonly runTests: boolean
  readonly json: boolean
  readonly strict: boolean
}

const ROOT = resolve(import.meta.dir, "..")
const MANIFEST_PATH = join(ROOT, "specs/frameworks/versions.json")
const SPEC_SCRIPT = join(ROOT, "scripts/verify-framework-specs.ts")
const MAX_OUTPUT_CHARS = 8_000
const FETCH_TIMEOUT_MS = 10_000

const readInlineFramework = (argv: readonly string[]): string | undefined => {
  const hit = argv.find((arg) => arg.startsWith("--framework="))
  return hit === undefined ? undefined : hit.slice("--framework=".length)
}

const findFrameworkArg = (argv: readonly string[]): string | undefined => {
  const inline = readInlineFramework(argv)
  if (inline !== undefined) return inline
  const idx = argv.indexOf("--framework")
  return idx < 0 ? undefined : argv[idx + 1]
}

const validateFrameworkFlag = (argv: readonly string[], framework: string | undefined): void => {
  const missing = argv.includes("--framework") && (framework === undefined || framework.length === 0)
  if (missing) throw new Error("Missing value for --framework <name>")
}

const parseCliArgs = (argv: readonly string[]): CliOptions => {
  const framework = findFrameworkArg(argv)
  validateFrameworkFlag(argv, framework)
  return {
    ...(framework !== undefined ? { framework } : {}),
    offline: argv.includes("--offline"),
    runTests: argv.includes("--run-tests"),
    json: argv.includes("--json"),
    strict: argv.includes("--strict"),
  }
}

const readManifest = (path: string): FrameworkManifest => {
  if (!existsSync(path)) throw new Error(`Missing framework manifest: ${path}`)
  return JSON.parse(readFileSync(path, "utf8")) as FrameworkManifest
}

const selectFrameworks = (manifest: FrameworkManifest, filter: string | undefined): readonly string[] => {
  const names = Object.keys(manifest.frameworks)
  if (filter === undefined) return names
  if (!Object.hasOwn(manifest.frameworks, filter)) {
    throw new Error(`Unknown framework "${filter}". Expected one of: ${names.join(", ")}`)
  }
  return [filter]
}

const matchesVerifiedVersion = (expected: string, latest: string): boolean => {
  if (expected === "latest") return true
  if (expected.endsWith(".x")) return latest.startsWith(expected.slice(0, -1))
  return latest === expected
}

const registryUrl = (pkg: string): string => `https://registry.npmjs.org/${encodeURIComponent(pkg).replace("%40", "@")}/latest`

const readLatestVersion = (payload: unknown): string | undefined => {
  if (typeof payload !== "object" || payload === null) return undefined
  const version = (payload as { readonly version?: unknown }).version
  return typeof version === "string" ? version : undefined
}

const toFetchVersion = (payload: unknown): { readonly version?: string; readonly error?: string } => {
  const version = readLatestVersion(payload)
  return version !== undefined ? { version } : { error: "Missing version field in registry response" }
}

const fetchLatestVersion = async (pkg: string): Promise<{ readonly version?: string; readonly error?: string }> => {
  try {
    const res = await fetch(registryUrl(pkg), { signal: AbortSignal.timeout(FETCH_TIMEOUT_MS) })
    return res.ok ? toFetchVersion(await res.json()) : { error: `HTTP ${res.status}` }
  } catch (err: unknown) {
    return { error: err instanceof Error ? err.message : String(err) }
  }
}

const makeDriftEntry = (framework: string, pkg: string, verifiedVersion: string, latestVersion: string): VersionDriftEntry => {
  const ok = matchesVerifiedVersion(verifiedVersion, latestVersion)
  return {
    framework,
    package: pkg,
    verifiedVersion,
    latestVersion,
    status: ok ? "ok" : "drifted",
    drifted: !ok,
    ...(ok ? {} : { reason: `Expected ${verifiedVersion}, npm latest is ${latestVersion}` }),
  }
}

export const checkPackageDrift = async (framework: string, pkg: string, verifiedVersion: string, offline: boolean): Promise<VersionDriftEntry> => {
  if (offline) return { framework, package: pkg, verifiedVersion, latestVersion: null, status: "skipped-offline", drifted: false }
  const fetched = await fetchLatestVersion(pkg)
  if (fetched.version === undefined) {
    return { framework, package: pkg, verifiedVersion, latestVersion: null, status: "fetch-error", drifted: false, reason: fetched.error ?? "Registry lookup failed" }
  }
  return makeDriftEntry(framework, pkg, verifiedVersion, fetched.version)
}

const collectVersionDrift = async (manifest: FrameworkManifest, selected: readonly string[], offline: boolean): Promise<readonly VersionDriftEntry[]> => {
  const entries: VersionDriftEntry[] = []
  for (const framework of selected) {
    const cfg = manifest.frameworks[framework]
    if (cfg === undefined) continue
    for (const [pkg, version] of Object.entries(cfg.verifiedVersions)) {
      entries.push(await checkPackageDrift(framework, pkg, version, offline))
    }
  }
  return entries
}

const buildSpecArgs = (opts: CliOptions): readonly string[] => {
  const args = [SPEC_SCRIPT, "--json"]
  if (opts.framework !== undefined) args.push("--framework", opts.framework)
  if (opts.strict) args.push("--strict")
  return args
}

const emptyFailedSpecReport = (strict: boolean, reason: string): SpecReport => ({
  ok: false,
  strict,
  bayleafAvailable: false,
  bayleafPath: null,
  summary: { total: 0, verified: 0, failed: 1, vacuous: 0, missing: 0, skippedNoBayleaf: 0 },
  results: [{ framework: "all", module: "verify-framework-specs.ts", path: "scripts/verify-framework-specs.ts", status: "failed", assertionCount: 0, reason }],
})

const parseSpecStdout = (stdout: string, stderr: string, strict: boolean): SpecReport => {
  try {
    return JSON.parse(stdout) as SpecReport
  } catch {
    return emptyFailedSpecReport(strict, stderr.trim() || "Failed to parse verify-framework-specs.ts JSON output")
  }
}

const runSpecVerification = (opts: CliOptions): SpecReport => {
  const res = spawnSync(process.execPath, [...buildSpecArgs(opts)], { cwd: ROOT, encoding: "utf8", timeout: 120_000 })
  return parseSpecStdout(res.stdout ?? "", res.stderr ?? "", opts.strict)
}

const truncate = (text: string): string => (text.length <= MAX_OUTPUT_CHARS ? text : `${text.slice(0, MAX_OUTPUT_CHARS)}\n... (truncated)`)

const runSingleCommand = (command: string): Omit<TestResultEntry, "framework" | "cached"> => {
  const res = spawnSync(command, { cwd: ROOT, shell: true, encoding: "utf8", timeout: 120_000 })
  const combined = [res.stdout ?? "", res.stderr ?? ""]
    .filter((s) => s.length > 0)
    .join("\n")
    .trim()
  const exitCode = res.status ?? 1
  return { command, ok: exitCode === 0, exitCode, output: truncate(combined) }
}

const runCachedCommand = (cache: Map<string, Omit<TestResultEntry, "framework" | "cached">>, framework: string, command: string): TestResultEntry => {
  const existing = cache.get(command)
  if (existing !== undefined) return { framework, ...existing, cached: true }
  const result = runSingleCommand(command)
  cache.set(command, result)
  return { framework, ...result, cached: false }
}

const runFrameworkTests = (manifest: FrameworkManifest, selected: readonly string[]): readonly TestResultEntry[] => {
  const cache = new Map<string, Omit<TestResultEntry, "framework" | "cached">>()
  return selected.map((framework) => runCachedCommand(cache, framework, manifest.frameworks[framework]?.conformanceTestCommand ?? ""))
}

const testsAllPassed = (results: readonly TestResultEntry[] | undefined): boolean => results === undefined || results.every((r) => r.ok)

const STRICT_FAIL_DRIFT_STATUSES = new Set<string>(["drifted", "fetch-error", "error", "unavailable"])

export const isStrictDriftFailure = (entry: VersionDriftEntry): boolean => entry.drifted || STRICT_FAIL_DRIFT_STATUSES.has(entry.status)

export const hasStrictFailure = (strict: boolean, specReport: SpecReport, versionDrift: readonly VersionDriftEntry[]): boolean => {
  if (!strict) return false
  return !specReport.bayleafAvailable || versionDrift.some(isStrictDriftFailure)
}

export const computeOverallOk = (strict: boolean, specReport: SpecReport, versionDrift: readonly VersionDriftEntry[], testResults?: readonly TestResultEntry[]): boolean =>
  specReport.ok && testsAllPassed(testResults) && !hasStrictFailure(strict, specReport, versionDrift)

const formatDriftLine = (entry: VersionDriftEntry): string =>
  `  drift:${entry.status.padEnd(15)} ${entry.framework} ${entry.package} expected=${entry.verifiedVersion} latest=${entry.latestVersion ?? "-"}${entry.reason === undefined ? "" : ` — ${entry.reason}`}`

const formatTestLine = (entry: TestResultEntry): string =>
  `  test:${entry.ok ? "pass" : "fail"}  ${entry.framework.padEnd(8)} (${entry.cached ? "cached" : `exit=${entry.exitCode}`}) ${entry.command}`

const printHumanSummary = (report: DriftReport): void => {
  console.log(`framework-drift: frameworks=${report.frameworks.join(",")} offline=${String(report.offline)} strict=${String(report.strict)}`)
  for (const entry of report.versionDrift) console.log(formatDriftLine(entry))
  const s = report.specReport.summary
  console.log(
    `  specs: total=${s.total} verified=${s.verified} failed=${s.failed} vacuous=${s.vacuous} missing=${s.missing} skipped-no-bayleaf=${s.skippedNoBayleaf} ok=${String(report.specReport.ok)}`
  )
  for (const test of report.testResults ?? []) console.log(formatTestLine(test))
  console.log(`framework-drift: ok=${String(report.ok)}`)
}

const emitReport = (report: DriftReport, json: boolean): void => {
  if (json) console.log(JSON.stringify(report, null, 2))
  else printHumanSummary(report)
}

const main = async (): Promise<number> => {
  const opts = parseCliArgs(process.argv.slice(2))
  const manifest = readManifest(MANIFEST_PATH)
  const frameworks = selectFrameworks(manifest, opts.framework)
  const versionDrift = await collectVersionDrift(manifest, frameworks, opts.offline)
  const specReport = runSpecVerification(opts)
  const testResults = opts.runTests ? runFrameworkTests(manifest, frameworks) : undefined
  const ok = computeOverallOk(opts.strict, specReport, versionDrift, testResults)
  const report: DriftReport = { ok, strict: opts.strict, offline: opts.offline, frameworks, versionDrift, specReport, ...(testResults !== undefined ? { testResults } : {}) }
  emitReport(report, opts.json)
  return ok ? 0 : 1
}

if (import.meta.main) {
  main().then(
    (code) => process.exit(code),
    (err: unknown) => {
      console.error(`framework-drift: ${err instanceof Error ? err.message : String(err)}`)
      process.exit(1)
    }
  )
}
