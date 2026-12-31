// Verify multi-framework Bayleaf Dafny contract kernels with vacuity guards.
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import { findBayleafBinary, proveDafnyWithBayleaf, type BayleafRunResult } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

type SpecStatus = "verified" | "failed" | "vacuous" | "missing" | "skipped-no-bayleaf"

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
interface ModuleReport {
  readonly framework: string
  readonly module: string
  readonly path: string
  readonly status: SpecStatus
  readonly assertionCount: number
  readonly durationMs?: number
  readonly solverVersionTag?: string
  readonly reason?: string
}
interface SummaryCounts {
  readonly total: number
  readonly verified: number
  readonly failed: number
  readonly vacuous: number
  readonly missing: number
  readonly skippedNoBayleaf: number
}
interface ConformanceReport {
  readonly ok: boolean
  readonly strict: boolean
  readonly bayleafAvailable: boolean
  readonly bayleafPath: string | null
  readonly summary: SummaryCounts
  readonly results: readonly ModuleReport[]
}
interface CliOptions {
  readonly framework?: string
  readonly json: boolean
  readonly strict: boolean
}

const ROOT = resolve(import.meta.dir, "..")
const MANIFEST_PATH = join(ROOT, "specs/frameworks/versions.json")
const SPEC_TIMEOUT_MS = 30_000

const readInlineFramework = (argv: readonly string[]): string | undefined => {
  const hit = argv.find((arg) => arg.startsWith("--framework="))
  return hit === undefined ? undefined : hit.slice("--framework=".length)
}

const findFrameworkArg = (argv: readonly string[]): string | undefined => {
  const inline = readInlineFramework(argv)
  if (inline !== undefined) return inline
  const idx = argv.indexOf("--framework")
  if (idx < 0) return undefined
  return argv[idx + 1]
}

const isBlankFramework = (value: string | undefined): boolean => value === undefined || value.length === 0

const parseCliArgs = (argv: readonly string[]): CliOptions => {
  const framework = findFrameworkArg(argv)
  if (argv.includes("--framework") && isBlankFramework(framework)) {
    throw new Error("Missing value for --framework <name>")
  }
  return {
    ...(framework !== undefined ? { framework } : {}),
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

const isDfyFile = (name: string, isFile: boolean): boolean => isFile && name.endsWith(".dfy")

const discoverDfyFiles = (dir: string): readonly string[] => {
  if (!existsSync(dir)) return []
  return readdirSync(dir, { withFileTypes: true })
    .filter((entry) => isDfyFile(entry.name, entry.isFile()))
    .map((entry) => entry.name)
}

const collectModuleNames = (specDir: string, expected: readonly string[]): readonly string[] => {
  const combined = new Set<string>([...expected, ...discoverDfyFiles(specDir)])
  return [...combined].sort((a, b) => a.localeCompare(b))
}

const pickFailureReason = (res: BayleafRunResult): string => {
  if (res.reason !== undefined) return res.reason
  if (res.counterexample !== undefined) return res.counterexample
  return `Bayleaf returned status "${res.status}"`
}

const mapBayleafResult = (framework: string, moduleName: string, relPath: string, res: BayleafRunResult): ModuleReport => {
  const verified = res.status === "verified"
  return {
    framework,
    module: moduleName,
    path: relPath,
    status: verified ? "verified" : "failed",
    assertionCount: res.assertionCount,
    durationMs: res.durationMs,
    solverVersionTag: res.solverVersionTag,
    ...(verified ? {} : { reason: pickFailureReason(res) }),
  }
}

const makeSkippedReport = (framework: string, moduleName: string, relPath: string, assertionCount: number, strict: boolean): ModuleReport => ({
  framework,
  module: moduleName,
  path: relPath,
  status: "skipped-no-bayleaf",
  assertionCount,
  reason: strict ? "native bayleaf binary required under --strict" : "native bayleaf binary not installed",
})

const verifyWithNativeBayleaf = async (framework: string, moduleName: string, relPath: string, source: string, nativeBin: string): Promise<ModuleReport> => {
  const res = await proveDafnyWithBayleaf(source, {
    fileName: moduleName,
    backend: "native",
    bayleafPath: nativeBin,
    ruleId: `screenproof/framework/${framework}/${moduleName}`,
    timeoutMs: SPEC_TIMEOUT_MS,
    skipVacuityCheck: true,
  })
  return mapBayleafResult(framework, moduleName, relPath, res)
}

const verifyModule = async (framework: string, specDir: string, moduleName: string, nativeBin: string | undefined, strict: boolean): Promise<ModuleReport> => {
  const absPath = join(specDir, moduleName)
  const relPath = relative(ROOT, absPath).replaceAll("\\", "/")
  if (!existsSync(absPath)) {
    return { framework, module: moduleName, path: relPath, status: "missing", assertionCount: 0, reason: `Spec file not found: ${relPath}` }
  }
  const source = readFileSync(absPath, "utf8")
  const vacuity = checkDafnyVacuity(source)
  if (vacuity.vacuous) {
    return { framework, module: moduleName, path: relPath, status: "vacuous", assertionCount: vacuity.assertionCount, reason: vacuity.reasons.join("; ") }
  }
  if (nativeBin === undefined) return makeSkippedReport(framework, moduleName, relPath, vacuity.assertionCount, strict)
  return verifyWithNativeBayleaf(framework, moduleName, relPath, source, nativeBin)
}

const verifyFramework = async (framework: string, entry: FrameworkManifestEntry, nativeBin: string | undefined, strict: boolean): Promise<readonly ModuleReport[]> => {
  const specDir = join(ROOT, entry.specDir)
  const reports: ModuleReport[] = []
  for (const moduleName of collectModuleNames(specDir, entry.modules)) reports.push(await verifyModule(framework, specDir, moduleName, nativeBin, strict))
  return reports
}
const countStatus = (results: readonly ModuleReport[], status: SpecStatus): number => results.filter((r) => r.status === status).length
const isHardFailure = (status: SpecStatus): boolean => status === "failed" || status === "vacuous" || status === "missing"
const buildReport = (results: readonly ModuleReport[], nativeBin: string | undefined, strict: boolean): ConformanceReport => {
  const hasHardFailure = results.some((r) => isHardFailure(r.status))
  const hasStrictSkip = strict && results.some((r) => r.status === "skipped-no-bayleaf")
  return {
    ok: !hasHardFailure && !hasStrictSkip,
    strict,
    bayleafAvailable: nativeBin !== undefined,
    bayleafPath: nativeBin ?? null,
    summary: {
      total: results.length,
      verified: countStatus(results, "verified"),
      failed: countStatus(results, "failed"),
      vacuous: countStatus(results, "vacuous"),
      missing: countStatus(results, "missing"),
      skippedNoBayleaf: countStatus(results, "skipped-no-bayleaf"),
    },
    results,
  }
}
const formatModuleLine = (r: ModuleReport): string => `  ${r.status.padEnd(18)} ${r.path} (${r.assertionCount} obligation(s))${r.reason === undefined ? "" : ` — ${r.reason}`}`
const printHumanReport = (report: ConformanceReport): void => {
  for (const r of report.results) console.log(formatModuleLine(r))
  const s = report.summary
  console.log(
    `framework-specs: total=${s.total} verified=${s.verified} failed=${s.failed} vacuous=${s.vacuous} missing=${s.missing} skipped-no-bayleaf=${s.skippedNoBayleaf} ok=${String(report.ok)}`
  )
}
const emitReport = (report: ConformanceReport, json: boolean): void => {
  if (json) console.log(JSON.stringify(report, null, 2))
  else printHumanReport(report)
}

const runSelectedFrameworks = async (
  manifest: FrameworkManifest,
  selected: readonly string[],
  nativeBin: string | undefined,
  strict: boolean
): Promise<readonly ModuleReport[]> => {
  const results: ModuleReport[] = []
  for (const name of selected) {
    const entry = manifest.frameworks[name]
    if (entry !== undefined) results.push(...(await verifyFramework(name, entry, nativeBin, strict)))
  }
  return results
}

const verifyCoreSpecs = async (nativeBin: string | undefined, strict: boolean): Promise<readonly ModuleReport[]> => {
  const coreDir = join(ROOT, "specs/core")
  if (!existsSync(coreDir)) return []
  const reports: ModuleReport[] = []
  for (const moduleName of [...discoverDfyFiles(coreDir)].sort((a, b) => a.localeCompare(b))) {
    reports.push(await verifyModule("core", coreDir, moduleName, nativeBin, strict))
  }
  return reports
}

const main = async (): Promise<number> => {
  const opts = parseCliArgs(process.argv.slice(2))
  const manifest = readManifest(MANIFEST_PATH)
  const selected = selectFrameworks(manifest, opts.framework)
  const nativeBin = findBayleafBinary()
  const coreResults = opts.framework === undefined ? await verifyCoreSpecs(nativeBin, opts.strict) : []
  const results = [...coreResults, ...(await runSelectedFrameworks(manifest, selected, nativeBin, opts.strict))]
  const report = buildReport(results, nativeBin, opts.strict)
  emitReport(report, opts.json)
  return report.ok ? 0 : 1
}

main().then(
  (code) => process.exit(code),
  (err: unknown) => {
    console.error(`framework-specs: ${err instanceof Error ? err.message : String(err)}`)
    process.exit(1)
  }
)
