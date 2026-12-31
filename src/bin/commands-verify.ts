// Unified verification CLI commands (check, prove) with step opt-outs, auto-fuzz, optional crawl, autofix, baselines, and VC cache.
import { existsSync, statSync } from "node:fs"
import { resolve } from "node:path"
import type { CrawlReport, GeometryReport, LaunchedEngineKind } from "../browser/index"
import { resolveConfigRules } from "../kernel/define"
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
import { createDeadlineSignal } from "./commands-doctor"
import { isStrict } from "./commands-extra"
import { runCrawlProbe } from "./crawl-probe"
import { parseFindingLocation } from "./format"
import { buildProjectSnapshot, detectProjectFeatures, scanProjectFiles } from "./fs-scan"
import { runAutoFuzzAudit } from "./fuzz-probe"
import { findMachineCandidates, proveCandidateMachines, resolveCache, runProveCommand } from "./prove-cmd"
import { runWatchLoop } from "./watch-cmd"

export { runProveCommand }

const EMPTY_AUDIT = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[], coveredRuleIds: new Set<string>() }
const EMPTY_RECEIPT_PARTS = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[] }
const isRuleOff = (entry: unknown): boolean => entry === "off" || (Array.isArray(entry) && entry[0] === "off")
const filterJsxByScope = (items: readonly ReceiptFinding[], onlyFiles: ReadonlySet<string> | undefined): readonly ReceiptFinding[] =>
  onlyFiles === undefined ? items : items.filter((f) => (!JSX_AUDIT_CODES.has(f.code) ? true : onlyFiles.has(parseFindingLocation(f.location).file.replaceAll("\\", "/"))))

const runCheckOnce = async (cli: ParsedCli, callerSignal: AbortSignal, sharedVcCache?: VcCache): Promise<number> => {
  const startMs = performance.now()
  const target = cli.positionals[0] ?? "."
  const absTarget = resolve(target)
  const isSingleFile = existsSync(absTarget) && statSync(absTarget).isFile()
  const configSearchDir = isSingleFile ? resolve(absTarget, "..") : absTarget
  const inputs = await loadCheckInputs(cli, configSearchDir)
  if (!inputs.ok) {
    process.stderr.write(inputs.error)
    return EXIT_USAGE
  }
  const { loaded, chart, baselineSet } = inputs

  const deadline = createDeadlineSignal(callerSignal, cli.maxDuration)
  try {
    const scan = scanProjectFiles(absTarget, {
      ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
      ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
      signal: deadline.signal,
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
    const resolvedMachines = cli.machines.map((m) => (existsSync(resolve(scan.rootDir, m)) ? m : resolve(process.cwd(), m)))
    const skipSmt = cli.profile === "fast" || cli.skip.has("smt")
    const skipStatic = cli.skip.has("static")
    const skipFormal = cli.skip.has("formal")
    const skipExtract = cli.skip.has("extract")
    const skipDeep = skipSmt || cli.skip.has("deep")
    const skipProve = skipSmt || cli.skip.has("prove")
    const skipFuzz = cli.skip.has("fuzz")
    const skipPlugins = cli.skip.has("plugins")
    const crawlUrl = cli.skip.has("crawl") ? undefined : cli.crawl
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
      const solverTag = skipSmt ? "no-smt" : `${getZ3Version()}|${findBayleafBinary() ? getBayleafVersion() : "no-bayleaf"}`
      const analysisKey = analysisCacheDir
        ? computeAnalysisCacheKey({
            packageVersion: getCliVersion(),
            rootDir: scan.rootDir,
            config: effectiveConfig,
            profile: cli.profile,
            runs: cli.runs ?? 200,
            seed: cli.seed ?? 1337,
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
        const sharedAstCache = new Map<string, import("typescript").SourceFile>()
        const cfgRules = effectiveConfig.rules ?? {}
        const deepEnabledRuleIds = new Set(
          DEEP_RULES.filter((p) => !isRuleOff(cfgRules["deep/*"]) && !isRuleOff(cfgRules["deep"]) && !isRuleOff(cfgRules[p]) && !isRuleOff(cfgRules[`${p}/*`]))
        )
        const vcCacheDir = cli.noCache ? undefined : cli.cacheDir !== undefined ? resolve(cli.cacheDir) : resolveDefaultVcCacheDir(scan.rootDir)
        const activeDeepRuleIds = skipDeep ? new Set<string>() : deepEnabledRuleIds
        const hasShardWork = !skipStatic || !skipFormal || activeDeepRuleIds.size > 0 || !skipExtract || !skipFuzz
        const useShards = cli.entry === undefined && hasShardWork && shouldUseParallelShards(scan.files, isSingleFile, deadline.signal.aborted)
        const baseVerifyOpts = {
          dir: scan.rootDir,
          ...(chart !== undefined ? { statechart: chart } : {}),
          ...(resolvedMachines.length > 0 && !skipProve ? { machines: resolvedMachines } : {}),
          strict: false,
          skipSmt: skipSmt || skipProve,
          noCache: cli.noCache,
          ...(vcCacheDir !== undefined ? { cacheDir: vcCacheDir } : {}),
          ...(vcCache !== undefined ? { cache: vcCache } : {}),
          astCache: sharedAstCache,
          signal: deadline.signal,
        }
        const extractOpts = {
          project: snapshot,
          enabledRuleIds,
          astCache: sharedAstCache,
          ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
          ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
          ...(onlyFiles ? { onlyFiles } : {}),
        }
        const formalOpts = {
          project: snapshot,
          enabledRuleIds,
          ...(vcCache ? { cache: vcCache } : {}),
          skipSmt,
          ...(skipProve ? { skipProve: true } : {}),
          ...(cli.seeds !== undefined ? { seeds: Array.from({ length: cli.seeds }, (_, i) => i) } : {}),
          ...(cli.checkMutations ? { checkMutations: true } : {}),
          signal: deadline.signal,
          astCache: sharedAstCache,
          ...(onlyFiles ? { onlyFiles } : {}),
        }
        const deepTask = () =>
          skipDeep
            ? Promise.resolve(EMPTY_AUDIT)
            : runDeepAudit({
                project: snapshot,
                skipSmt: false,
                astCache: sharedAstCache,
                enabledRuleIds: deepEnabledRuleIds,
                ...(vcCache ? { cache: vcCache } : {}),
                signal: deadline.signal,
                ...(onlyFiles ? { onlyFiles } : {}),
              })
        const extractTask = () => (skipExtract ? Promise.resolve(EMPTY_AUDIT) : runAutoExtractAudit(extractOpts))
        const fuzzTask = () =>
          skipFuzz || deadline.signal.aborted
            ? Promise.resolve(EMPTY_RECEIPT_PARTS)
            : runAutoFuzzAudit({
                project: snapshot,
                runs: cli.runs ?? 200,
                seed: cli.seed ?? 1337,
                twice: cli.twice,
                ...(onlyFiles ? { onlyFiles } : {}),
                signal: deadline.signal,
              })
        const crawlTask = () =>
          crawlUrl === undefined
            ? Promise.resolve(undefined)
            : runCrawlProbe({
                url: crawlUrl,
                engine: cli.engine,
                strictLayout: cli.strictLayout,
                allowRemoteBlood: cli.allowRemoteBlood,
                ...(chart !== undefined ? { statechart: chart } : {}),
                signal: deadline.signal,
              })
        const proveStandaloneTask = async () => {
          if (!skipFormal || skipProve || deadline.signal.aborted) return { proved: [] as ReceiptClaim[], findings: [] as ReceiptFinding[], cancelled: false }
          const candidates = findMachineCandidates(absTarget, scan, { ...(onlyFiles ? { onlyFiles } : {}) })
          return candidates.length === 0
            ? { proved: [] as ReceiptClaim[], findings: [] as ReceiptFinding[], cancelled: false }
            : proveCandidateMachines(candidates, {
                rootDir: scan.rootDir,
                isSingleFile,
                target,
                timeoutMs: cli.maxDuration ?? 10_000,
                ...(vcCache ? { vcCache } : {}),
                ...(cli.seed !== undefined ? { seed: cli.seed } : {}),
                signal: deadline.signal,
                callerSignal,
              })
        }

        const [[projectRes, formalRes, extractRes, deepRes, fuzzRes], crawlRes, standaloneProveRes] = await Promise.all([
          useShards
            ? Promise.all([
                runShardedCheck({
                  rootDir: scan.rootDir,
                  project: snapshot,
                  enabledRuleIds,
                  deepEnabledRuleIds: activeDeepRuleIds,
                  skipSmt,
                  skipFormal,
                  skipStatic,
                  skipProve,
                  runExtract: !skipExtract,
                  runFuzz: !skipFuzz && !deadline.signal.aborted,
                  ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
                  ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
                  fuzzRuns: cli.runs ?? 200,
                  fuzzSeed: cli.seed ?? 1337,
                  fuzzTwice: cli.twice,
                  ...(onlyFiles ? { onlyFiles } : {}),
                  ...(vcCacheDir !== undefined ? { cacheDir: vcCacheDir } : {}),
                  signal: deadline.signal,
                }),
                verifyProject({ ...baseVerifyOpts, jsx: { files: [], readFile: snapshot.readFile } }),
                skipFormal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers({ ...formalOpts, skipSmt: true, passMode: "global" }),
              ]).then(async ([sh, proj, glob]) => {
                if (sh !== undefined) {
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
                const [p, f, ext, d, fz] = await Promise.all([
                  verifyProject({ ...baseVerifyOpts, jsx: { files: skipStatic ? [] : scan.files, readFile: snapshot.readFile } }),
                  skipFormal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers(formalOpts),
                  extractTask(),
                  deepTask(),
                  fuzzTask(),
                ])
                return [p, f, ext, d, fz] as const
              })
            : Promise.all([
                verifyProject({
                  ...baseVerifyOpts,
                  jsx: { ...(cli.entry !== undefined ? { entry: cli.entry } : {}), files: skipStatic ? [] : scan.files, readFile: snapshot.readFile },
                }),
                skipFormal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers(formalOpts),
                extractTask(),
                deepTask(),
                fuzzTask(),
              ]),
          crawlTask(),
          proveStandaloneTask(),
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
          skipPlugins || deadline.signal.aborted
            ? EMPTY_RECEIPT_PARTS
            : await runRules({
                target,
                project: snapshot,
                config: { ...effectiveConfig, rules: { ...effectiveConfig.rules, ...offOverrides } },
                builtInPlugins: ALL_BUILTIN_PLUGINS,
                providers: createVerifyProviders({ ...(vcCache !== undefined ? { cache: vcCache } : {}), signal: deadline.signal }),
              })

        const staticFindings = skipStatic ? rawReceipt.findings.filter((f) => !JSX_AUDIT_CODES.has(f.code)) : filterJsxByScope(rawReceipt.findings, onlyFiles)
        const scopedFormalFindings = filterJsxByScope(formalRes.findings, onlyFiles)
        const staticProved = skipStatic ? rawReceipt.proved.filter((p) => p.subject !== "jsx-audit") : rawReceipt.proved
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
        crawlUrl,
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

const resolveWatchRoot = (rawTarget: string | undefined): string => {
  const target = resolve(rawTarget ?? ".")
  return existsSync(target) && statSync(target).isFile() ? resolve(target, "..") : target
}

/** Run unified `screenproof check [PATH]` across all enabled steps, optional `--crawl <url>`, and `--watch`. */
export const runCheckCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  if (!cli.watch) return runCheckOnce(cli, callerSignal)
  const rootDir = resolveWatchRoot(cli.positionals[0])
  const vcCache = resolveCache(cli, rootDir)
  return runWatchLoop({ rootDir, signal: callerSignal, onRun: () => runCheckOnce(cli, callerSignal, vcCache) })
}
