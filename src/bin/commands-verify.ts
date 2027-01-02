// Unified verification CLI commands (check, prove) with step opt-outs, auto-fuzz, optional crawl, autofix, baselines, and VC cache.
import { CompilerAbortedError, closeCompiler } from "../lang/ts/client"
import { scanExtensions } from "../kernel/project-sources"
import { existsSync, statSync } from "node:fs"
import { resolve } from "node:path"
import type { CrawlReport, GeometryReport, LaunchedEngineKind } from "../browser/index"
import { BUILTIN_FRAMEWORK_PLUGINS, getFrameworkPlugins } from "../frameworks/index"
import { matchGlob, resolveConfigRules, ruleSettingSeverity } from "../kernel/define"
import { runRules } from "../kernel/runner"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { analysisCacheFor } from "./check-cache"
import { readAnalysisCache, writeAnalysisCache } from "../verify/analysis-cache"
import { runAutoExtractAudit } from "../verify/auto-extract-audit"
import { resolveDefaultVcCacheDir, type VcCache } from "../verify/cache"
import { createVerifyProviders } from "../verify/core"
import { runDeepAudit } from "../verify/deep-audit"
import { runFormalVerifiers } from "../verify/formal-verifiers"
import { verifyProject } from "../verify/runner"
import { runShardedCheck, shouldUseParallelShards } from "../verify/shard-dispatch"
import {
  activateDiscoveredPlugins,
  applyConfigSeverities,
  buildRuleSeverityMap,
  DEEP_RULES,
  loadCheckInputs,
  resolveEffectiveConfig,
  resolveSkipFlags,
  type SkipFlags,
  resolveRuleSelection,
  scopeFiles,
} from "./check-config"
import { finalizeCheckRun, RESCAN_AFTER_FIX } from "./check-finalize"
import { EXIT_CANCELLED, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { createDeadlineSignal, hasEnabledDeepPrefix } from "./commands-doctor"
import { isStrict } from "./commands-extra"
import { browser, fuzz } from "../standard/runtime"
import { scanCoverage, scanFailures } from "./scan-coverage"
import { buildProjectSnapshot, detectProjectFeatures, resolveCommonTargetDir, scanProjectTargets } from "./fs-scan"
import { getStandardPlugins, portableModels } from "../standard/index"
import { findMachineCandidates, proveCandidateMachines, resolveCache, runProveCommand } from "./prove-cmd"
import { runWatchLoop } from "./watch-cmd"

export { runProveCommand }

const DEFAULT_AUTO_FUZZ_RUNS = 200
const DEFAULT_FUZZ_SEED = 1337
const EMPTY_AUDIT = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[], coveredRuleIds: new Set<string>() }
const EMPTY_RECEIPT_PARTS = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[] }
const resolveTargetDir = (absTarget: string, isSingleFile: boolean): string => (isSingleFile ? resolve(absTarget, "..") : absTarget)

interface PhaseRunInput {
  readonly cli: ParsedCli
  readonly target: string
  readonly absTarget: string
  readonly isSingleFile: boolean
  readonly scan: ReturnType<typeof scanProjectTargets>
  readonly snapshot: ReturnType<typeof buildProjectSnapshot>
  readonly effectiveConfig: ReturnType<typeof resolveEffectiveConfig>
  readonly ruleSeverityMap: Map<string, "off" | "warn" | "error">
  readonly enabledRuleIds: Set<string>
  readonly hasCustomFrameworkPlugins: boolean
  readonly skips: SkipFlags
  readonly solverTimeoutMs: number | undefined
  readonly chart: Parameters<typeof browser.crawl>[0]["statechart"]
  readonly resolvedMachines: readonly string[]
  readonly onlyFiles: ReadonlySet<string> | undefined
  readonly vcCache: VcCache | undefined
  readonly signal: AbortSignal
  readonly callerSignal: AbortSignal
}

const runAnalysisPhases = async (input: PhaseRunInput) => {
  const { cli, scan, snapshot, effectiveConfig, skips, solverTimeoutMs, chart, resolvedMachines, onlyFiles, vcCache, signal } = input
  const sharedAstCache = new Map<string, import("../lang/ts").SourceFile>()
  const activePrefixes = DEEP_RULES.filter((p) => hasEnabledDeepPrefix(p, effectiveConfig.rules ?? {}, input.ruleSeverityMap))
  const otherDeep = new Set(
    getFrameworkPlugins("deep")
      .filter((p) => p.id !== "react")
      .flatMap((p) => p.rules.map((r) => r.id))
  )
  const deepEnabledRuleIds = new Set([...input.enabledRuleIds].filter((id) => otherDeep.has(id) || activePrefixes.some((p) => id.startsWith(p + "/"))))
  const activeDeepRuleIds = skips.deep ? new Set<string>() : deepEnabledRuleIds
  const vcCacheDir = cli.noCache ? undefined : cli.cacheDir !== undefined ? resolve(cli.cacheDir) : resolveDefaultVcCacheDir(scan.rootDir)
  const authOpts = effectiveConfig.authFunctions !== undefined && effectiveConfig.authFunctions.length > 0 ? { authFunctions: effectiveConfig.authFunctions } : {}
  const runs = cli.runs ?? DEFAULT_AUTO_FUZZ_RUNS
  const seed = cli.seed ?? DEFAULT_FUZZ_SEED
  const hasShardWork = !skips.static || !skips.formal || activeDeepRuleIds.size > 0 || !skips.extract || !skips.fuzz
  const builtinById = new Map(BUILTIN_FRAMEWORK_PLUGINS.map((p) => [p.id, p]))
  const hasCustomFrameworkPlugins = input.hasCustomFrameworkPlugins || getFrameworkPlugins().some((p) => builtinById.get(p.id) !== p)
  const useShards =
    !input.cli.rules.length && cli.entry === undefined && hasShardWork && shouldUseParallelShards(scan.files, input.isSingleFile, signal.aborted, hasCustomFrameworkPlugins)
  const baseVerifyOpts = {
    dir: scan.rootDir,
    ...(onlyFiles ? { onlyFiles } : {}),
    ...(scan.capHit && scan.capHit !== "cancelled" ? { capHit: scan.capHit } : {}),
    jsx: {
      files: scan.files,
      readFile: snapshot.readFile,
      skipSmt: skips.smt,
      enabledRuleIds: skips.static ? new Set<string>() : input.enabledRuleIds,
      ...(cli.entry !== undefined ? { entry: cli.entry } : {}),
      ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
      ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
    },
    ...(chart !== undefined ? { statechart: chart, maxStates: effectiveConfig.engines?.maxStates } : {}),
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
    options: new Map(resolveConfigRules(effectiveConfig, getStandardPlugins()).map((p) => [p.rule.id, p.options])),
    enabledRuleIds: input.enabledRuleIds,
    ...(vcCache ? { cache: vcCache } : {}),
    skipSmt: skips.smt,
    ...(skips.prove ? { skipProve: true } : {}),
    ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
    ...(cli.seeds !== undefined ? { seeds: Array.from({ length: cli.seeds }, (_, i) => i) } : {}),
    ...(cli.checkMutations ? { checkMutations: true } : {}),
    signal,
    astCache: sharedAstCache,
    allProjectPaths: scan.files,
    ...(scan.capHit && scan.capHit !== "cancelled" ? { capHit: scan.capHit } : {}),
    ...(onlyFiles ? { onlyFiles } : {}),
  }
  const extractTask = async () =>
    skips.extract
      ? Promise.resolve(EMPTY_AUDIT)
      : runAutoExtractAudit({
          skipSmt: skips.smt,
          options: formalOpts.options,
          project: snapshot,
          enabledRuleIds: input.enabledRuleIds,
          astCache: sharedAstCache,
          signal,
          ...(vcCache ? { cache: vcCache } : {}),
          ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
          ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
          ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
          ...authOpts,
          ...(onlyFiles ? { onlyFiles } : {}),
        })
  const deepTask = async () =>
    skips.deep
      ? Promise.resolve(EMPTY_AUDIT)
      : runDeepAudit({
          options: formalOpts.options,
          project: snapshot,
          skipSmt: skips.smt,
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
      : fuzz.runMachines({ project: snapshot, runs, seed, twice: cli.twice, ...(onlyFiles ? { onlyFiles } : {}), signal })
  const runUnsharded = async () =>
    Promise.all([verifyProject(baseVerifyOpts), skips.formal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers(formalOpts), extractTask(), deepTask(), fuzzTask()])
  if (!useShards) return runUnsharded()
  const [sh, proj, glob] = await Promise.all([
    runShardedCheck({
      options: formalOpts.options,
      rootDir: scan.rootDir,
      project: snapshot,
      enabledRuleIds: input.enabledRuleIds,
      deepEnabledRuleIds: activeDeepRuleIds,
      skipSmt: skips.smt,
      skipFormal: skips.formal,
      skipStatic: true,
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
      ...(scan.capHit && scan.capHit !== "cancelled" ? { capHit: scan.capHit } : {}),
      ...(vcCacheDir !== undefined ? { cacheDir: vcCacheDir } : {}),
      ...(solverTimeoutMs !== undefined ? { timeoutMs: solverTimeoutMs } : {}),
      signal,
    }),
    // Import reachability and parse status depend on the whole snapshot.
    verifyProject(baseVerifyOpts),
    skips.formal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers({ ...formalOpts, passMode: "global" }),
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

const runCheckPass = async (cli: ParsedCli, callerSignal: AbortSignal, sharedVcCache?: VcCache): Promise<number> => {
  const startMs = performance.now()
  const targets = cli.positionals.length > 0 ? cli.positionals : ["."]
  const target = targets.length === 1 ? targets[0]! : targets.join(", ")
  const absTarget = resolve(targets[0]!)
  const isSingleFile = targets.length === 1 && existsSync(absTarget) && statSync(absTarget).isFile()
  const configDir = targets.length === 1 ? resolveTargetDir(absTarget, isSingleFile) : resolveCommonTargetDir(targets)
  const inputs = await loadCheckInputs(cli, configDir)
  if (!inputs.ok) {
    process.stderr.write(inputs.error)
    return EXIT_USAGE
  }
  const { loaded, chart, baselineSet } = inputs

  const deadline = createDeadlineSignal(callerSignal, cli.maxDuration)
  const onDeadlineAbort = (): void => void closeCompiler().catch(() => undefined)
  if (deadline.signal.aborted) onDeadlineAbort()
  else deadline.signal.addEventListener("abort", onDeadlineAbort, { once: true })
  try {
    const discovered = await activateDiscoveredPlugins(configDir, resolveEffectiveConfig(loaded.config, cli.profile))
    try {
      const ignorePatterns = loaded.config.ignore ?? []
      const scan = scanProjectTargets(targets, {
        ignore: (rel) => ignorePatterns.some((pat) => matchGlob(pat, rel)),
        ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
        ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
        signal: deadline.signal,
        extensions: scanExtensions(
          discovered.config,
          getFrameworkPlugins().filter((p) => !BUILTIN_FRAMEWORK_PLUGINS.includes(p))
        ),
      })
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
      const sources = new Map<string, string>()
      if (cli.fix)
        for (const file of scan.files) {
          if (onlyFiles !== undefined && !onlyFiles.has(file)) continue
          const source = snapshot.readFile(file)
          if (source !== undefined) sources.set(file, source)
        }
      const resolvedMachines = cli.machines.map((m) => (existsSync(resolve(scan.rootDir, m)) ? m : resolve(process.cwd(), m)))
      const baseSkips = resolveSkipFlags(cli)
      const effectiveConfig = discovered.config
      const ruleSelection = resolveRuleSelection(cli.rules, effectiveConfig)
      if (!ruleSelection.ok) {
        if (cli.json || cli.agent) process.stdout.write(`${JSON.stringify({ ok: false, error: ruleSelection.error }, null, cli.json ? 2 : 0)}\n`)
        else process.stderr.write(`${ruleSelection.error}\n`)
        return EXIT_USAGE
      }
      const skips: SkipFlags = ruleSelection.active
        ? {
            ...baseSkips,
            static: baseSkips.static || ruleSelection.skipOverrides.static,
            deep: baseSkips.deep || ruleSelection.skipOverrides.deep,
            extract: baseSkips.extract || ruleSelection.skipOverrides.extract,
            fuzz: baseSkips.fuzz || ruleSelection.skipOverrides.fuzz,
            prove: baseSkips.prove || ruleSelection.skipOverrides.prove,
            plugins: baseSkips.plugins || ruleSelection.skipOverrides.plugins,
          }
        : baseSkips
      const ruleSeverityMap = buildRuleSeverityMap(effectiveConfig)
      const resolvedPlans = resolveConfigRules(effectiveConfig, getStandardPlugins())
      const enabledRuleIds = new Set<string>()
      const turnOn: Record<string, "warn" | "error"> = {}
      for (const { rule, severity } of resolvedPlans) {
        const id = rule.id
        if (ruleSelection.active && !ruleSelection.selectedRuleIds.has(id)) continue
        if (severity !== "off") enabledRuleIds.add(id)
        else if (ruleSelection.active && effectiveConfig.rules?.[id] === undefined) {
          const requested = rule.defaultSeverity === "warn" ? "warn" : "error"
          ruleSeverityMap.set(id, requested)
          enabledRuleIds.add(id)
          turnOn[id] = requested
        } else if (effectiveConfig.overrides?.some((o) => o.rules?.[id] !== undefined && ruleSettingSeverity(o.rules[id]) !== "off")) enabledRuleIds.add(id)
      }
      const reuse = await analysisCacheFor({
        cli,
        config: effectiveConfig,
        snapshot,
        features,
        onlyFiles,
        chart,
        machines: resolvedMachines,
        skipSmt: skips.smt,
        signal: deadline.signal,
        bypass:
          ruleSelection.active || scan.capHit !== undefined || discovered.hasCustomFrameworkPlugins || getFrameworkPlugins().some((p) => !BUILTIN_FRAMEWORK_PLUGINS.includes(p)),
      })
      const cachedSnapshot = reuse ? readAnalysisCache(reuse.dir, reuse.key) : undefined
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
          hasCustomFrameworkPlugins: discovered.hasCustomFrameworkPlugins,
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
            : browser.crawl({
                url: skips.crawlUrl,
                engine: cli.engine,
                strictLayout: cli.strictLayout,
                allowRemoteBlood: cli.allowRemoteBlood,
                ...(chart !== undefined ? { statechart: chart } : {}),
                signal: deadline.signal,
              })
        try {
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
          const offIds = ruleSelection.active ? resolvedPlans.filter((p) => !ruleSelection.selectedRuleIds.has(p.rule.id)).map((p) => p.rule.id) : []
          const offOverrides = Object.fromEntries(offIds.map((id) => [id, "off" as const]))
          const pluginReceipt =
            skips.plugins || deadline.signal.aborted
              ? EMPTY_RECEIPT_PARTS
              : await runRules({
                  target,
                  project: snapshot,
                  coveredSourceRuleIds: coveredRules,
                  config: {
                    ...effectiveConfig,
                    rules: { ...effectiveConfig.rules, ...turnOn, ...offOverrides },
                    ...(solverTimeoutMs !== undefined ? { engines: { ...effectiveConfig.engines, smtTimeoutMs: solverTimeoutMs } } : {}),
                  },
                  builtInPlugins: portableModels,
                  providers: createVerifyProviders({ ...(vcCache !== undefined ? { cache: vcCache } : {}), signal: deadline.signal }),
                })
          const crawlPart = crawlRes?.status === "completed" ? crawlRes : { findings: crawlRes?.findings ?? [], proved: [], trustBoundary: [] }
          const parts = [formalRes, extractRes, deepRes, pluginReceipt, fuzzRes, { ...standaloneProveRes, trustBoundary: [] }, crawlPart, rawReceipt]
          findings = applyConfigSeverities(
            parts.flatMap((p) => p.findings),
            effectiveConfig,
            ruleSeverityMap
          )
          proved = parts.flatMap((p) => p.proved)
          trustBoundary = parts.flatMap((p) => p.trustBoundary)
          if (
            reuse &&
            !scan.exclusions.readFailures.size &&
            !deadline.signal.aborted &&
            !callerSignal.aborted &&
            !findings.some((f) => f.meta?.analysisFailure) &&
            reuse.unchanged()
          ) {
            writeAnalysisCache(reuse.dir, reuse.key, { findings, proved, trustBoundary, runnerInconclusive })
          }
        } catch (error) {
          if (!(error instanceof CompilerAbortedError)) throw error
          findings = [
            {
              code: deadline.didTimeout() ? "cap/max-duration" : "core/cancelled",
              location: scan.rootDir,
              severity: "inconclusive",
              level: "unverified",
              message: "Analysis was cancelled before completion.",
              meta: { analysisFailure: true },
            },
          ]
          proved = []
          trustBoundary = []
          runnerInconclusive = true
        }
      }

      const coverage = scanCoverage(scan.files, scan.exclusions, onlyFiles)
      return await finalizeCheckRun({
        sources,
        cli,
        target,
        rootDir: scan.rootDir,
        fileCount: coverage.selectedFiles,
        coverage,
        scanFailures: scanFailures(scan.exclusions),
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
    deadline.signal.removeEventListener("abort", onDeadlineAbort)
    deadline.cleanup()
  }
}

const runCheckOnce = async (cli: ParsedCli, signal: AbortSignal, cache?: VcCache): Promise<number> => {
  const result = await runCheckPass(cli, signal, cache)
  if (result !== RESCAN_AFTER_FIX) return result
  process.stderr.write("Rechecking edited sources.\n")
  return runCheckPass({ ...cli, fix: false, diff: false }, signal, cache)
}

/** Run unified `screenproof check [PATH]` across all enabled steps, optional `--crawl <url>`, and `--watch`. */
export const runCheckCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  if (!cli.watch) return runCheckOnce(cli, callerSignal)
  const targets = cli.positionals.length > 0 ? cli.positionals : ["."]
  const rootDir = resolveCommonTargetDir(targets)
  const vcCache = resolveCache(cli, rootDir)
  return runWatchLoop({ rootDir, signal: callerSignal, onRun: async () => runCheckOnce(cli, callerSignal, vcCache) })
}
