// Public SDK for authoring, composing, and testing Screenproof framework plugins.
import { existsSync, readFileSync } from "node:fs"
import { basename, resolve } from "node:path"
import { inheritLanguages, type FileQuery, type ListFiles, type ReadSource } from "../kernel/project-sources"
import { indexFiles } from "../kernel/sources"
import type { LanguageId } from "../lang/registry"
import type { ProjectSource, SourceIssue, SourceModels, SourceOf, SourceResult, UnavailableSource } from "../lang/sources"
import { createPluginAst, createPluginAstSync } from "../plugins/ast"
import type { PluginAstCall, PluginAstExport, PluginAstFile, PluginAstFunction, PluginAstImport, PluginAstJsxElement, PluginAstOptions } from "../plugins/ast"
import { loadTypeScript, type TsModule } from "../verify/ast-utils"
import { proveDafnyWithBayleaf, type BayleafBackend } from "../verify/bayleaf"
import { proveAgainstFrameworkKernel, type BuiltinKernelId, type ComposeKernelOptions, type ComposeKernelResult, type KernelId } from "../verify/kernel-compose"
import { checkDafnyVacuity } from "../verify/vacuity"
import { getFrameworkPlugin, getFrameworkPlugins, registerFrameworkPlugin, unregisterFrameworkPlugin, runFramework, withFrameworkParseAst, withFrameworkSources } from "./registry"
import type {
  FrameworkAuthorContext,
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkPluginInput,
  FrameworkRuleSpec,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
} from "./types"

export { createPluginAst, createPluginAstSync, getFrameworkPlugin, getFrameworkPlugins, registerFrameworkPlugin, unregisterFrameworkPlugin }
export type {
  BuiltinKernelId,
  ComposeKernelOptions,
  ComposeKernelResult,
  FileQuery,
  FrameworkAuthorContext,
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkPluginInput,
  FrameworkRuleSpec,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
  KernelId,
  LanguageId,
  ListFiles,
  PluginAstCall,
  PluginAstExport,
  PluginAstFile,
  PluginAstFunction,
  PluginAstImport,
  PluginAstJsxElement,
  PluginAstOptions,
  ProjectSource,
  ReadSource,
  SourceIssue,
  SourceModels,
  SourceOf,
  SourceResult,
  UnavailableSource,
}

export interface FrameworkPluginFixture {
  readonly name: string
  /** Files in any language. As in the CLI, `codeFiles` has only TypeScript and JavaScript. `files` and `source` give the others. */
  readonly files: readonly FrameworkSourceFile[]
  readonly expectedRuleIds?: readonly string[]
  readonly skipSmt?: boolean
  readonly timeoutMs?: number
  readonly bayleafBackend?: BayleafBackend
}

export interface FrameworkPluginTestFixtures {
  readonly positive?: readonly FrameworkPluginFixture[]
  readonly negative?: readonly FrameworkPluginFixture[]
  readonly assert?: boolean
  readonly skipKernelCheck?: boolean
  readonly timeoutMs?: number
  readonly bayleafBackend?: BayleafBackend
}

export interface KernelCheckResult {
  readonly kernelId: string
  readonly specPath: string
  readonly ok: boolean
  readonly vacuous: boolean
  readonly status: "proved" | "refuted" | "vacuous" | "timeout" | "unknown" | "unavailable" | "skipped"
  readonly reason?: string
}

export interface FixtureCheckResult {
  readonly kind: "positive" | "negative"
  readonly name: string
  readonly ok: boolean
  readonly firedRuleIds: readonly string[]
  readonly missingRuleIds: readonly string[]
  readonly uncleanCounterexamples: readonly string[]
  readonly failures: readonly string[]
}

export interface FrameworkPluginTestReport {
  readonly schemaVersion: 1
  readonly pluginId: string
  readonly ok: boolean
  readonly kernels: readonly KernelCheckResult[]
  readonly fixtures: readonly FixtureCheckResult[]
  readonly failures: readonly string[]
}

const RAW_SOLVER_NOISE_RE =
  /DafnyDt!|poly!|\bv_\d+__|\bcall_arg_[A-Za-z0-9_]+|_module\.|\(define-fun|\(declare-|\(assert\b|\(check-sat|\(get-model|\$Is_|\$Heap|CanCall|!val!|[∀∃⇒¬∧∨⊢λ]/i

const normalizeVerify =
  (plugin: FrameworkPluginInput): FrameworkPlugin["verify"] =>
  async (ctx) => {
    const out = await plugin.verify(withFrameworkSources(ctx, plugin))
    return {
      findings: out.findings,
      proved: out.proved,
      coveredRuleIds: out.coveredRuleIds ?? new Set<string>(),
      trustBoundary: out.trustBoundary ?? [],
    }
  }

/** Define and minimally validate a Screenproof framework plugin, defaulting optional verify output fields. */
export const defineFrameworkPlugin = (plugin: FrameworkPluginInput): FrameworkPlugin => {
  if (plugin.id.trim().length === 0) throw new Error("Framework plugin id must be non-empty.")
  if (plugin.displayName.trim().length === 0) throw new Error(`Framework plugin "${plugin.id}" displayName must be non-empty.`)
  return inheritLanguages({
    ...plugin,
    apiVersion: plugin.apiVersion ?? 1,
    cue: (ctx: FrameworkVerifyContext) => plugin.cue(withFrameworkSources(ctx, plugin)),
    verify: normalizeVerify(plugin),
  })
}

/** Compose a user-extracted Dafny module against a verified Screenproof framework kernel. */
export const composeWithKernel = (opts: ComposeKernelOptions): Promise<ComposeKernelResult> => proveAgainstFrameworkKernel(opts)

const optTimeout = (ms: number | undefined): { readonly timeoutMs?: number } => (ms !== undefined ? { timeoutMs: ms } : {})
const optBackend = (b: BayleafBackend | undefined): { readonly bayleafBackend?: BayleafBackend } => (b !== undefined ? { bayleafBackend: b } : {})

const buildFixtureContext = (fixture: FrameworkPluginFixture, defaults: FrameworkPluginTestFixtures, ts: TsModule | undefined): FrameworkVerifyContext => {
  const byPath = new Map(fixture.files.map((file) => [file.path, file]))
  const project = { rootDir: ".", files: [...byPath.keys()], readFile: (path: string) => byPath.get(path)?.code }
  const { codeFiles, tsxFiles } = indexFiles(project)
  const supplied = ({ path }: { readonly path: string }) => byPath.get(path)!
  return withFrameworkParseAst(
    {
      project,
      codeFiles: codeFiles.map(supplied),
      tsxFiles: tsxFiles.map(supplied),
      allProjectPaths: project.files,
      skipSmt: fixture.skipSmt ?? false,
      ...optTimeout(fixture.timeoutMs ?? defaults.timeoutMs),
      ...optBackend(fixture.bayleafBackend ?? defaults.bayleafBackend),
    },
    ts
  )
}

const checkCounterexampleClean = (ce: string | undefined): boolean => ce === undefined || !RAW_SOLVER_NOISE_RE.test(ce)

const findUncleanCounterexamples = (output: FrameworkVerifyOutput): readonly string[] =>
  output.findings.filter((f) => !checkCounterexampleClean(f.counterexample)).map((f) => `${f.code}: ${f.counterexample ?? ""}`)

const BAYLEAF_STATUS_MAP: Readonly<Record<string, KernelCheckResult["status"]>> = {
  verified: "proved",
  sat: "refuted",
  unknown: "unknown",
  timeout: "timeout",
  unavailable: "unavailable",
}

const resolveKernelPath = (specPath: string | undefined): string | undefined => {
  if (specPath === undefined) return undefined
  const absPath = resolve(specPath)
  return existsSync(absPath) ? absPath : undefined
}

const optReason = (reason: string | undefined): { readonly reason?: string } => (reason !== undefined ? { reason } : {})

const proveKernelFile = async (pluginId: string, kernelId: string, absPath: string, source: string, opts: FrameworkPluginTestFixtures): Promise<KernelCheckResult> => {
  const proof = await proveDafnyWithBayleaf(source, {
    fileName: basename(absPath),
    ruleId: `plugin-test/${pluginId}/${kernelId}`,
    ...optTimeout(opts.timeoutMs),
    backend: opts.bayleafBackend ?? "auto",
    skipVacuityCheck: true,
  })
  const status = BAYLEAF_STATUS_MAP[proof.status] ?? "unknown"
  return { kernelId, specPath: absPath, ok: status === "proved", vacuous: false, status, ...optReason(proof.reason) }
}

const verifyOneKernel = async (pluginId: string, kernel: FrameworkKernelSpec, opts: FrameworkPluginTestFixtures): Promise<KernelCheckResult | undefined> => {
  const absPath = resolveKernelPath(kernel.specPath)
  if (absPath === undefined) return undefined
  const source = readFileSync(absPath, "utf8")
  const vacuity = checkDafnyVacuity(source)
  if (vacuity.vacuous) {
    return { kernelId: kernel.id, specPath: absPath, ok: false, vacuous: true, status: "vacuous", reason: vacuity.reasons.join("; ") }
  }
  if (opts.skipKernelCheck === true) return { kernelId: kernel.id, specPath: absPath, ok: true, vacuous: false, status: "skipped" }
  return proveKernelFile(pluginId, kernel.id, absPath, source, opts)
}

const runKernelChecks = async (plugin: FrameworkPlugin, opts: FrameworkPluginTestFixtures): Promise<readonly KernelCheckResult[]> => {
  const results: KernelCheckResult[] = []
  for (const kernel of plugin.kernels) {
    const res = await verifyOneKernel(plugin.id, kernel, opts)
    if (res !== undefined) results.push(res)
  }
  return results
}

const checkPositiveMissing = (fixture: FrameworkPluginFixture, firedSet: ReadonlySet<string>): readonly string[] =>
  (fixture.expectedRuleIds ?? []).filter((id) => !firedSet.has(id))

const missingFailure = (name: string, missing: readonly string[]): readonly string[] =>
  missing.length > 0 ? [`positive fixture "${name}" missing expected rule(s): ${missing.join(", ")}`] : []

const emptyFailure = (fixture: FrameworkPluginFixture, firedIds: readonly string[]): readonly string[] =>
  (fixture.expectedRuleIds?.length ?? 0) === 0 && firedIds.length === 0 ? [`positive fixture "${fixture.name}" produced zero findings`] : []

const noiseFailure = (name: string, unclean: readonly string[]): readonly string[] =>
  unclean.length > 0 ? [`positive fixture "${name}" emitted raw solver noise in counterexample(s): ${unclean.join(" | ")}`] : []

const runPositiveFixture = async (
  plugin: FrameworkPlugin,
  fixture: FrameworkPluginFixture,
  opts: FrameworkPluginTestFixtures,
  ts: TsModule | undefined
): Promise<FixtureCheckResult> => {
  const output = await runFramework(plugin, buildFixtureContext(fixture, opts, ts))
  const rules = new Map(plugin.rules.map((r) => [r.id, r]))
  const firedRuleIds = [
    ...new Set(
      output.findings
        .filter((f) => {
          const rule = rules.get(f.code)
          return (
            rule &&
            f.severity !== "inconclusive" &&
            (rule.proofLevel === "unverified" || rule.proofLevel === "ast-pattern" || (f.level !== undefined && f.level !== "unverified" && f.level !== "ast-pattern"))
          )
        })
        .map((f) => f.code)
    ),
  ]
  const missingRuleIds = checkPositiveMissing(fixture, new Set(firedRuleIds))
  const uncleanCounterexamples = findUncleanCounterexamples(output)
  const failures = [...missingFailure(fixture.name, missingRuleIds), ...emptyFailure(fixture, firedRuleIds), ...noiseFailure(fixture.name, uncleanCounterexamples)]
  return { kind: "positive", name: fixture.name, ok: failures.length === 0, firedRuleIds, missingRuleIds, uncleanCounterexamples, failures }
}

const runNegativeFixture = async (
  plugin: FrameworkPlugin,
  fixture: FrameworkPluginFixture,
  opts: FrameworkPluginTestFixtures,
  ts: TsModule | undefined
): Promise<FixtureCheckResult> => {
  const output = await runFramework(plugin, buildFixtureContext(fixture, opts, ts))
  const firedRuleIds = [...new Set(output.findings.map((f) => f.code))]
  const failures = firedRuleIds.length > 0 ? [`negative fixture "${fixture.name}" reported false positive(s): ${firedRuleIds.join(", ")}`] : []
  const required = fixture.expectedRuleIds ?? plugin.rules.map((rule) => rule.id)
  const missingRuleIds = required.filter((id) => {
    const rule = plugin.rules.find((r) => r.id === id)
    if (!rule || !output.coveredRuleIds.has(id)) return true
    return rule.proofLevel !== "unverified" && rule.proofLevel !== "ast-pattern" && !output.proved.some((c) => (c.ruleId ?? c.subject) === id)
  })
  if (!required.length || missingRuleIds.length)
    failures.push(`negative fixture "${fixture.name}" did not establish coverage for ${missingRuleIds.join(", ") || "any declared rule"}`)
  return { kind: "negative", name: fixture.name, ok: failures.length === 0, firedRuleIds, missingRuleIds, uncleanCounterexamples: [], failures }
}

const collectKernelFailures = (kernels: readonly KernelCheckResult[]): readonly string[] =>
  kernels.filter((k) => !k.ok).map((k) => `kernel "${k.kernelId}" (${k.specPath}) failed with status "${k.status}": ${k.reason ?? "verification failed"}`)

const runFixtureList = async (
  plugin: FrameworkPlugin,
  list: readonly FrameworkPluginFixture[],
  runner: (p: FrameworkPlugin, f: FrameworkPluginFixture, o: FrameworkPluginTestFixtures, ts: TsModule | undefined) => Promise<FixtureCheckResult>,
  opts: FrameworkPluginTestFixtures,
  ts: TsModule | undefined
): Promise<readonly FixtureCheckResult[]> => {
  const out: FixtureCheckResult[] = []
  for (const fixture of list) out.push(await runner(plugin, fixture, opts, ts))
  return out
}

const maybeThrowReport = (report: FrameworkPluginTestReport, shouldAssert: boolean): FrameworkPluginTestReport => {
  if (!report.ok && shouldAssert) {
    throw new Error(`Framework plugin "${report.pluginId}" failed tests:\n- ${report.failures.join("\n- ")}`)
  }
  return report
}

/**
 * Test a framework plugin against its declared kernels (vacuity + Bayleaf) and positive/negative fixtures.
 * Throws a clear assertion error when `fixtures.assert !== false` and any check fails.
 */
export const testFrameworkPlugin = async (plugin: FrameworkPlugin, fixtures: FrameworkPluginTestFixtures): Promise<FrameworkPluginTestReport> => {
  const ts = await loadTypeScript()
  const kernels = await runKernelChecks(plugin, fixtures)
  const positives = await runFixtureList(plugin, fixtures.positive ?? [], runPositiveFixture, fixtures, ts)
  const negatives = await runFixtureList(plugin, fixtures.negative ?? [], runNegativeFixture, fixtures, ts)
  const allFixtures = [...positives, ...negatives]
  const failures = [...collectKernelFailures(kernels), ...allFixtures.flatMap((f) => f.failures)]
  const report: FrameworkPluginTestReport = { schemaVersion: 1, pluginId: plugin.id, ok: failures.length === 0, kernels, fixtures: allFixtures, failures }
  return maybeThrowReport(report, fixtures.assert !== false)
}
