// Unified verification CLI commands (check, prove) with step opt-outs, auto-fuzz, optional crawl, autofix, baselines, and VC cache.
import { existsSync, statSync } from "node:fs"
import { resolve } from "node:path"
import type { CrawlReport, GeometryReport, LaunchedEngineKind } from "../browser/index"
import { matchGlob, resolveConfigRules } from "../kernel/define"
import { runRules } from "../kernel/runner"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { computeAnalysisCacheKey, readAnalysisCache, resolveAnalysisCacheDir, writeAnalysisCache } from "../verify/analysis-cache"
import { runAutoExtractAudit } from "../verify/auto-extract-audit"
import { findBayleafBinary, getBayleafVersion } from "../verify/bayleaf"
import { resolveDefaultVcCacheDir, type VcCache } from "../verify/cache"
import { createVerifyProviders } from "../verify/core"
import { runDeepAudit } from "../verify/deep-audit"
import { runFormalVerifiers } from "../verify/formal-verifiers"
import { verifyProject } from "../verify/runner"
import { runShardedCheck, shouldUseParallelShards } from "../verify/shard-dispatch"
import { getZ3Version } from "../verify/smt"
import {
  activateDiscoveredPlugins,
  applyConfigSeverities,
  buildRuleSeverityMap,
  DEEP_RULES,
  JSX_AUDIT_CODES,
  loadCheckInputs,
  resolveEffectiveConfig,
  scopeFiles,
} from "./check-config"
import { finalizeCheckRun } from "./check-finalize"
import { EXIT_CANCELLED, EXIT_USAGE, getCliVersion, type ParsedCli } from "./cli-args"
import { createDeadlineSignal, getBayleafWasmTag, hasEnabledDeepPrefix } from "./commands-doctor"
import { isStrict } from "./commands-extra"
import { runCrawlProbe } from "./crawl-probe"
import { parseFindingLocation } from "./format"
import { buildProjectSnapshot, detectProjectFeatures, scanProjectFiles } from "./fs-scan"
import { runAutoFuzzAudit } from "./fuzz-probe"
import { findMachineCandidates, proveCandidateMachines, resolveCache, runProveCommand } from "./prove-cmd"
import { runWatchLoop } from "./watch-cmd"

export { runProveCommand }

const DEFAULT_AUTO_FUZZ_RUNS = 200
const DEFAULT_FUZZ_SEED = 1337
const EMPTY_AUDIT = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[], coveredRuleIds: new Set<string>() }
const EMPTY_RECEIPT_PARTS = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[] }
const filterJsxByScope = (items: readonly ReceiptFinding[], onlyFiles: ReadonlySet<string> | undefined): readonly ReceiptFinding[] =>
  onlyFiles === undefined ? items : items.filter((f) => (!JSX_AUDIT_CODES.has(f.code) ? true : onlyFiles.has(parseFindingLocation(f.location).file.replaceAll("\\", "/"))))

const resolveTargetDir = (absTarget: string, isSingleFile: boolean): string => (isSingleFile ? resolve(absTarget, "..") : absTarget)

interface SkipFlags {
  readonly smt: boolean
  readonly static: boolean
  readonly formal: boolean
  readonly extract: boolean
  readonly deep: boolean
  readonly prove: boolean
  readonly fuzz: boolean
  readonly plugins: boolean
  readonly crawlUrl: string | undefined
}

const resolveSkipFlags = (cli: ParsedCli): SkipFlags => {
  const smt = cli.profile === "fast" || cli.skip.has("smt")
  return {
    smt,
    static: cli.skip.has("static"),
    formal: cli.skip.has("formal"),
    extract: cli.skip.has("extract"),
    deep: smt || cli.skip.has("deep"),
    prove: smt || cli.skip.has("prove"),
    fuzz: cli.skip.has("fuzz"),
    plugins: cli.skip.has("plugins"),
    crawlUrl: cli.skip.has("crawl") ? undefined : cli.crawl,
  }
}

interface PhaseRunInput {
  readonly cli: ParsedCli
  readonly target: string
  readonly absTarget: string
  readonly isSingleFile: boolean
  readonly scan: ReturnType<typeof scanProjectFiles>
  readonly snapshot: ReturnType<typeof buildProjectSnapshot>
  readonly effectiveConfig: ReturnType<typeof resolveEffectiveConfig>
  readonly ruleSeverityMap: Map<string, "off" | "warn" | "error">
  readonly enabledRuleIds: Set<string>
  readonly skips: SkipFlags
  readonly solverTimeoutMs: number | undefined
  readonly chart: Parameters<typeof runCrawlProbe>[0]["statechart"]
  readonly resolvedMachines: readonly string[]
  readonly onlyFiles: ReadonlySet<string> | undefined
  readonly vcCache: VcCache | undefined
  readonly signal: AbortSignal
  readonly callerSignal: AbortSignal
}

const runAnalysisPhases = async (input: PhaseRunInput) => {
  const { cli, scan, snapshot, effectiveConfig, skips, solverTimeoutMs, chart, resolvedMachines, onlyFiles, vcCache, signal } = input
  const sharedAstCache = new Map<string, import("typescript").SourceFile>()
  const deepEnabledRuleIds = new Set(DEEP_RULES.filter((p) => hasEnabledDeepPrefix(p, effectiveConfig.rules ?? {}, input.ruleSeverityMap)))
  const activeDeepRuleIds = skips.deep ? new Set<string>() : deepEnabledRuleIds
  const vcCacheDir = cli.noCache ? undefined : cli.cacheDir !== undefined ? resolve(cli.cacheDir) : resolveDefaultVcCacheDir(scan.rootDir)
  const authOpts = effectiveConfig.authFunctions !== undefined && effectiveConfig.authFunctions.length > 0 ? { authFunctions: effectiveConfig.authFunctions } : {}
  const runs = cli.runs ?? DEFAULT_AUTO_FUZZ_RUNS
  const seed = cli.seed ?? DEFAULT_FUZZ_SEED
  const hasShardWork = !skips.static || !skips.formal || activeDeepRuleIds.size > 0 || !skips.extract || !skips.fuzz
  const useShards = cli.entry === undefined && hasShardWork && shouldUseParallelShards(scan.files, input.isSingleFile, signal.aborted)
  const baseVerifyOpts = {
    dir: scan.rootDir,
    ...(chart !== undefined ? { statechart: chart } : {}),
    ...(resolvedMachines.length > 0 && !skips.prove ? { machines: resolvedMachines } : {}),
    strict: false,
    skipSmt: skips.smt || skips.prove,
    noCache: cli.noCache,
    ...(vcCacheDir !== undefined ? { cacheDir: vcCacheDir } : {}),
    ...(vcCache !== undefined ? { cache: vcCache } : {}),
    astCache: sharedAstCache,
    signal,
  }
  const formalOpts = {
    project: snapshot,
    enabledRuleIds: input.enabledRuleIds,
    ...(vcCache ? { cache: vcCache } : {}),
    skipSmt: skips.smt,
    ...(skips.prove ? { skipProve: true } : {}),
    ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
    ...(cli.seeds !== undefined ? { seeds: Array.from({ length: cli.seeds }, (_, i) => i) } : {}),
    ...(cli.checkMutations ? { checkMutations: true } : {}),
    signal,
    astCache: sharedAstCache,
    ...(onlyFiles ? { onlyFiles } : {}),
  }
  const extractTask = () =>
    skips.extract
      ? Promise.resolve(EMPTY_AUDIT)
      : runAutoExtractAudit({
          project: snapshot,
          enabledRuleIds: input.enabledRuleIds,
          astCache: sharedAstCache,
          ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
          ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
          ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
          ...authOpts,
          ...(onlyFiles ? { onlyFiles } : {}),
        })
  const deepTask = () =>
    skips.deep
      ? Promise.resolve(EMPTY_AUDIT)
      : runDeepAudit({
          project: snapshot,
          skipSmt: false,
          astCache: sharedAstCache,
          enabledRuleIds: deepEnabledRuleIds,
          ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
          ...(vcCache ? { cache: vcCache } : {}),
          signal,
          ...(onlyFiles ? { onlyFiles } : {}),
        })
  const fuzzTask = () =>
    skips.fuzz || signal.aborted
      ? Promise.resolve(EMPTY_RECEIPT_PARTS)
      : runAutoFuzzAudit({ project: snapshot, runs, seed, twice: cli.twice, ...(onlyFiles ? { onlyFiles } : {}), signal })
  const runUnsharded = () =>
    Promise.all([
      verifyProject({
        ...baseVerifyOpts,
        jsx: { ...(cli.entry !== undefined ? { entry: cli.entry } : {}), files: skips.static ? [] : scan.files, readFile: snapshot.readFile },
      }),
      skips.formal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers(formalOpts),
      extractTask(),
      deepTask(),
      fuzzTask(),
    ])
  if (!useShards) return runUnsharded()
  const [sh, proj, glob] = await Promise.all([
    runShardedCheck({
      rootDir: scan.rootDir,
      project: snapshot,
      enabledRuleIds: input.enabledRuleIds,
      deepEnabledRuleIds: activeDeepRuleIds,
      skipSmt: skips.smt,
      skipFormal: skips.formal,
      skipStatic: skips.static,
      skipProve: skips.prove,
      runExtract: !skips.extract,
      runFuzz: !skips.fuzz && !signal.aborted,
      ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
      ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
      ...authOpts,
      fuzzRuns: runs,
      fuzzSeed: seed,
      fuzzTwice: cli.twice,
      ...(onlyFiles ? { onlyFiles } : {}),
      ...(vcCacheDir !== undefined ? { cacheDir: vcCacheDir } : {}),
      ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
      signal,
    }),
    verifyProject({ ...baseVerifyOpts, jsx: { files: [], readFile: snapshot.readFile } }),
    skips.formal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers({ ...formalOpts, skipSmt: true, passMode: "global" }),
  ])
  if (sh === undefined) return runUnsharded()
  return [
    proj,
    {
      findings: [...sh.findings, ...glob.findings],
      proved: [...sh.proved, ...glob.proved],
      trustBoundary: [...sh.trustBoundary, ...glob.trustBoundary],
      coveredRuleIds: new Set([...sh.coveredRuleIds, ...glob.coveredRuleIds]),
    },
    sh.extractResult ?? EMPTY_AUDIT,
    EMPTY_AUDIT,
    sh.fuzzResult ?? EMPTY_RECEIPT_PARTS,
  ] as const
}

const runStandaloneProveTask = async (input: PhaseRunInput) => {
  if (!input.skips.formal || input.skips.prove || input.signal.aborted) {
    return { proved: [] as ReceiptClaim[], findings: [] as ReceiptFinding[], cancelled: false }
  }
  const candidates = findMachineCandidates(input.absTarget, input.scan, { ...(input.onlyFiles ? { onlyFiles: input.onlyFiles } : {}) })
  if (candidates.length === 0) return { proved: [] as ReceiptClaim[], findings: [] as ReceiptFinding[], cancelled: false }
  return proveCandidateMachines(candidates, {
    rootDir: input.scan.rootDir,
    isSingleFile: input.isSingleFile,
    target: input.target,
    ...(input.solverTimeoutMs !== undefined ? { timeoutMs: input.solverTimeoutMs } : {}),
    ...(input.vcCache ? { vcCache: input.vcCache } : {}),
    ...(input.cli.seed !== undefined ? { seed: input.cli.seed } : {}),
    signal: input.signal,
    callerSignal: input.callerSignal,
  })
}

const runCheckOnce = async (cli: ParsedCli, callerSignal: AbortSignal, sharedVcCache?: VcCache): Promise<number> => {
  const startMs = performance.now()
  const target = cli.positionals[0] ?? "."
  const absTarget = resolve(target)
  const isSingleFile = existsSync(absTarget) && statSync(absTarget).isFile()
  const inputs = await loadCheckInputs(cli, resolveTargetDir(absTarget, isSingleFile))
  if (!inputs.ok) {
    process.stderr.write(inputs.error)
    return EXIT_USAGE
  }
  const { loaded, chart, baselineSet } = inputs

  const deadline = createDeadlineSignal(callerSignal, cli.maxDuration)
  try {
    const rawScan = scanProjectFiles(absTarget, {
      ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
      ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
      signal: deadline.signal,
    })
    const ignorePatterns = loaded.config.ignore ?? []
    const scan = ignorePatterns.length > 0 ? { ...rawScan, files: rawScan.files.filter((rel) => !ignorePatterns.some((pat) => matchGlob(pat, rel))) } : rawScan
    if (callerSignal.aborted) {
      process.stderr.write("Cancelled.\n")
      return EXIT_CANCELLED
    }
    const features = detectProjectFeatures(scan.rootDir, scan.files)
    const snapshot = buildProjectSnapshot(scan, features)
    const vcCache = sharedVcCache ?? resolveCache(cli, scan.rootDir)
    const scoped = scopeFiles(cli, scan.rootDir)
    if (!scoped.ok) {
      process.stderr.write(scoped.error)
      return EXIT_USAGE
    }
    const { onlyFiles, label: scopeLabel } = scoped
    const resolvedMachines = cli.machines.map((m) => (existsSync(resolve(scan.rootDir, m)) ? m : resolve(process.cwd(), m)))
    const skips = resolveSkipFlags(cli)
    const discovered = await activateDiscoveredPlugins(scan.rootDir, resolveEffectiveConfig(loaded.config, cli.profile))
    try {
      const effectiveConfig = discovered.config
      const ruleSeverityMap = buildRuleSeverityMap(effectiveConfig)
      const enabledRuleIds = new Set(
        resolveConfigRules(effectiveConfig, ALL_BUILTIN_PLUGINS)
          .filter((p) => p.severity !== "off")
          .map((p) => p.rule.id)
      )
      const bypassAnalysisCache = cli.skip.size > 0 || cli.crawl !== undefined || (effectiveConfig.plugins?.length ?? 0) > 0
      const analysisCacheDir = cli.noCache || bypassAnalysisCache ? undefined : resolveAnalysisCacheDir(scan.rootDir, cli.cacheDir)
      const solverTag = skips.smt ? "no-smt" : `${getZ3Version()}|${findBayleafBinary() ? getBayleafVersion() : getBayleafWasmTag()}`
      const analysisKey = analysisCacheDir
        ? computeAnalysisCacheKey({
            packageVersion: getCliVersion(),
            rootDir: scan.rootDir,
            config: effectiveConfig,
            profile: cli.profile,
            runs: cli.runs ?? DEFAULT_AUTO_FUZZ_RUNS,
            seed: cli.seed ?? DEFAULT_FUZZ_SEED,
            twice: cli.twice,
            solverVersionTag: solverTag,
            ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
            ...(cli.maxDuration !== undefined ? { maxDuration: cli.maxDuration } : {}),
            ...(cli.entry !== undefined ? { entry: cli.entry } : {}),
            features,
            ...(onlyFiles !== undefined ? { onlyFiles } : {}),
            ...(chart !== undefined ? { chart } : {}),
            machines: resolvedMachines,
            files: scan.files,
          })
        : undefined
      const cachedSnapshot = analysisCacheDir && analysisKey ? readAnalysisCache(analysisCacheDir, analysisKey) : undefined
      let findings: ReceiptFinding[], proved: ReceiptClaim[], trustBoundary: TrustBoundaryItem[], runnerInconclusive: boolean
      let crawlMissingChromium = false
      let crawlHtml: { geometry?: GeometryReport; crawl?: CrawlReport; engine?: LaunchedEngineKind } | undefined

      if (cachedSnapshot !== undefined) {
        findings = [...cachedSnapshot.findings]
        proved = [...cachedSnapshot.proved]
        trustBoundary = [...cachedSnapshot.trustBoundary]
        runnerInconclusive = cachedSnapshot.runnerInconclusive
      } else {
        const solverTimeoutMs = cli.timeout ?? effectiveConfig.engines?.smtTimeoutMs
        const phaseInput: PhaseRunInput = {
          cli,
          target,
          absTarget,
          isSingleFile,
          scan,
          snapshot,
          effectiveConfig,
          ruleSeverityMap,
          enabledRuleIds,
          skips,
          solverTimeoutMs,
          chart,
          resolvedMachines,
          onlyFiles,
          vcCache,
          signal: deadline.signal,
          callerSignal,
        }
        const crawlTask = () =>
          skips.crawlUrl === undefined
            ? Promise.resolve(undefined)
            : runCrawlProbe({
                url: skips.crawlUrl,
                engine: cli.engine,
                strictLayout: cli.strictLayout,
                allowRemoteBlood: cli.allowRemoteBlood,
                ...(chart !== undefined ? { statechart: chart } : {}),
                signal: deadline.signal,
              })
        const [[projectRes, formalRes, extractRes, deepRes, fuzzRes], crawlRes, standaloneProveRes] = await Promise.all([
          runAnalysisPhases(phaseInput),
          crawlTask(),
          runStandaloneProveTask(phaseInput),
        ])
        if (standaloneProveRes.cancelled || crawlRes?.status === "cancelled") return EXIT_CANCELLED
        if (crawlRes?.status === "skipped-needs-chromium") crawlMissingChromium = isStrict(cli) || cli.strictLayout || cli.engine === "chromium"
        if (crawlRes?.status === "completed")
          crawlHtml = { engine: crawlRes.engine, geometry: crawlRes.geometry, ...(crawlRes.crawl !== undefined ? { crawl: crawlRes.crawl } : {}) }

        const { receipt: rawReceipt } = projectRes
        runnerInconclusive = projectRes.inconclusive
        const coveredRules = new Set([...formalRes.coveredRuleIds, ...extractRes.coveredRuleIds, ...deepRes.coveredRuleIds])
        const offOverrides = Object.fromEntries([...coveredRules].map((id) => [id, "off" as const]))
        const pluginReceipt =
          skips.plugins || deadline.signal.aborted
            ? EMPTY_RECEIPT_PARTS
            : await runRules({
                target,
                project: snapshot,
                config: {
                  ...effectiveConfig,
                  rules: { ...effectiveConfig.rules, ...offOverrides },
                  ...(solverTimeoutMs !== undefined ? { engines: { ...effectiveConfig.engines, smtTimeoutMs: solverTimeoutMs } } : {}),
                },
                builtInPlugins: ALL_BUILTIN_PLUGINS,
                providers: createVerifyProviders({ ...(vcCache !== undefined ? { cache: vcCache } : {}), signal: deadline.signal }),
              })

        const staticFindings = skips.static ? rawReceipt.findings.filter((f) => !JSX_AUDIT_CODES.has(f.code)) : filterJsxByScope(rawReceipt.findings, onlyFiles)
        const scopedFormalFindings = filterJsxByScope(formalRes.findings, onlyFiles)
        const staticProved = skips.static ? rawReceipt.proved.filter((p) => p.subject !== "jsx-audit") : rawReceipt.proved
        const crawlFindings = crawlRes ? crawlRes.findings : []
        const crawlProved = crawlRes?.status === "completed" ? crawlRes.proved : []
        const crawlTrust = crawlRes?.status === "completed" ? crawlRes.trustBoundary : []

        findings = applyConfigSeverities(
          [
            ...scopedFormalFindings,
            ...extractRes.findings,
            ...deepRes.findings,
            ...pluginReceipt.findings,
            ...fuzzRes.findings,
            ...standaloneProveRes.findings,
            ...crawlFindings,
            ...staticFindings,
          ],
          effectiveConfig,
          ruleSeverityMap
        )
        proved = [
          ...formalRes.proved,
          ...extractRes.proved,
          ...deepRes.proved,
          ...pluginReceipt.proved,
          ...fuzzRes.proved,
          ...standaloneProveRes.proved,
          ...crawlProved,
          ...staticProved,
        ]
        trustBoundary = [
          ...formalRes.trustBoundary,
          ...extractRes.trustBoundary,
          ...deepRes.trustBoundary,
          ...pluginReceipt.trustBoundary,
          ...fuzzRes.trustBoundary,
          ...crawlTrust,
          ...rawReceipt.trustBoundary,
        ]
        if (analysisCacheDir && analysisKey && scan.capHit === undefined && !deadline.signal.aborted && !callerSignal.aborted) {
          writeAnalysisCache(analysisCacheDir, analysisKey, { findings, proved, trustBoundary, runnerInconclusive })
        }
      }

      return finalizeCheckRun({
        cli,
        target,
        rootDir: scan.rootDir,
        fileCount: scan.files.length,
        capHit: scan.capHit,
        didTimeout: deadline.didTimeout(),
        loaded,
        effectiveConfig,
        features,
        onlyFiles,
        scopeLabel,
        baselineSet,
        findings,
        proved,
        trustBoundary,
        discoveredWarnings: discovered.warnings,
        runnerInconclusive,
        crawlMissingChromium,
        crawlUrl: skips.crawlUrl,
        crawlHtml,
        callerAborted: callerSignal.aborted,
        startMs,
      })
    } finally {
      discovered.cleanup()
    }
  } finally {
    deadline.cleanup()
  }
}

/** Run unified `screenproof check [PATH]` across all enabled steps, optional `--crawl <url>`, and `--watch`. */
export const runCheckCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  if (!cli.watch) return runCheckOnce(cli, callerSignal)
  const absTarget = resolve(cli.positionals[0] ?? ".")
  const rootDir = resolveTargetDir(absTarget, existsSync(absTarget) && statSync(absTarget).isFile())
  const vcCache = resolveCache(cli, rootDir)
  return runWatchLoop({ rootDir, signal: callerSignal, onRun: () => runCheckOnce(cli, callerSignal, vcCache) })
}
