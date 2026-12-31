// lemmascript-exempt(io-adapter): Unified verification CLI commands (check, prove) with step opt-outs, auto-fuzz, optional crawl, autofix, baselines, and VC cache.
import { existsSync, statSync } from "node:fs"
import { relative, resolve } from "node:path"
import { writeHtmlReport, type CrawlReport, type GeometryReport, type LaunchedEngineKind } from "../browser/index"
import { resolveConfigRules } from "../kernel/define"
import { runRules } from "../kernel/runner"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import { computeAnalysisCacheKey, readAnalysisCache, resolveAnalysisCacheDir, writeAnalysisCache } from "../verify/analysis-cache"
import { applyAutofixes } from "../verify/autofix"
import { runAutoExtractAudit } from "../verify/auto-extract-audit"
import { findBayleafBinary, getBayleafVersion } from "../verify/bayleaf"
import { resolveDefaultVcCacheDir } from "../verify/cache"
import { createVerifyProviders } from "../verify/core"
import { runDeepAudit } from "../verify/deep-audit"
import { runFormalVerifiers } from "../verify/formal-verifiers"
import { verifyProject } from "../verify/runner"
import { runShardedCheck, shouldUseParallelShards } from "../verify/shard-dispatch"
import { getZ3Version } from "../verify/smt"
import { applyConfigSeverities, buildRuleSeverityMap, DEEP_RULES, JSX_AUDIT_CODES, loadCheckInputs, resolveEffectiveConfig, scopeFiles } from "./check-config"
import { EXIT_CANCELLED, EXIT_USAGE, getCliVersion, type ParsedCli } from "./cli-args"
import { emitReceipt } from "./commands"
import { applyBaseline, createDeadlineSignal, matchesRulePatterns, writeBaselineFile } from "./commands-doctor"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { runCrawlProbe } from "./crawl-probe"
import { parseFindingLocation } from "./format"
import { buildProjectSnapshot, detectProjectFeatures, scanProjectFiles } from "./fs-scan"
import { runAutoFuzzAudit } from "./fuzz-probe"
import { findMachineCandidates, proveCandidateMachines, resolveCache, runProveCommand } from "./prove-cmd"

export { runProveCommand }

const EMPTY_AUDIT = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[], coveredRuleIds: new Set<string>() }
const EMPTY_RECEIPT_PARTS = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[] }
const isRuleOff = (entry: unknown): boolean => entry === "off" || (Array.isArray(entry) && entry[0] === "off")
const filterJsxByScope = (items: readonly ReceiptFinding[], onlyFiles: ReadonlySet<string> | undefined): readonly ReceiptFinding[] =>
  onlyFiles === undefined ? items : items.filter((f) => (!JSX_AUDIT_CODES.has(f.code) ? true : onlyFiles.has(parseFindingLocation(f.location).file.replaceAll("\\", "/"))))

/** Run unified `screenproof check [PATH]` across all enabled steps and optional `--crawl <url>`. */
export const runCheckCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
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
    const strict = isStrict(cli)
    const vcCache = resolveCache(cli, scan.rootDir)
    const { onlyFiles, label: scopeLabel } = scopeFiles(cli, scan.rootDir)
    const skipSmt = cli.profile === "fast" || cli.skip.has("smt")
    const skipStatic = cli.skip.has("static")
    const skipFormal = cli.skip.has("formal")
    const skipExtract = cli.skip.has("extract")
    const skipDeep = skipSmt || cli.skip.has("deep")
    const skipProve = skipSmt || cli.skip.has("prove")
    const skipFuzz = cli.skip.has("fuzz")
    const skipPlugins = cli.skip.has("plugins")
    const crawlUrl = cli.skip.has("crawl") ? undefined : cli.crawl
    const effectiveConfig = resolveEffectiveConfig(loaded.config, cli.profile)
    const ruleSeverityMap = buildRuleSeverityMap(effectiveConfig)
    const enabledRuleIds = new Set(
      resolveConfigRules(effectiveConfig, ALL_BUILTIN_PLUGINS)
        .filter((p) => p.severity !== "off")
        .map((p) => p.rule.id)
    )
    const bypassAnalysisCache = cli.skip.size > 0 || cli.crawl !== undefined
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
          machines: cli.machines,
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
      const hasShardSkip = skipStatic || skipFormal || cli.skip.has("deep") || cli.skip.has("prove") || cli.skip.has("smt")
      const useShards = cli.entry === undefined && !hasShardSkip && shouldUseParallelShards(scan.files, isSingleFile, deadline.signal.aborted)
      const baseVerifyOpts = {
        dir: scan.rootDir,
        ...(chart !== undefined ? { statechart: chart } : {}),
        ...(cli.machines.length > 0 && !skipProve ? { machines: cli.machines } : {}),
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
          : runAutoFuzzAudit({ project: snapshot, runs: cli.runs ?? 200, seed: cli.seed ?? 1337, twice: cli.twice, ...(onlyFiles ? { onlyFiles } : {}), signal: deadline.signal })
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

      const [projectRes, formalRes, extractRes, deepRes] = useShards
        ? await Promise.all([
            runShardedCheck({
              rootDir: scan.rootDir,
              project: snapshot,
              enabledRuleIds,
              deepEnabledRuleIds,
              skipSmt,
              ...(onlyFiles ? { onlyFiles } : {}),
              ...(vcCacheDir !== undefined ? { cacheDir: vcCacheDir } : {}),
              signal: deadline.signal,
            }),
            verifyProject({ ...baseVerifyOpts, jsx: { files: [], readFile: snapshot.readFile } }),
            runFormalVerifiers({ ...formalOpts, skipSmt: true, passMode: "global" }),
            extractTask(),
          ]).then(async ([sh, proj, glob, ext]) => {
            if (sh !== undefined) {
              return [
                proj,
                {
                  findings: [...sh.findings, ...glob.findings],
                  proved: [...sh.proved, ...glob.proved],
                  trustBoundary: [...sh.trustBoundary, ...glob.trustBoundary],
                  coveredRuleIds: new Set([...sh.coveredRuleIds, ...glob.coveredRuleIds]),
                },
                ext,
                EMPTY_AUDIT,
              ] as const
            }
            const [p, f, d] = await Promise.all([
              verifyProject({ ...baseVerifyOpts, jsx: { files: scan.files, readFile: snapshot.readFile } }),
              runFormalVerifiers(formalOpts),
              deepTask(),
            ])
            return [p, f, ext, d] as const
          })
        : await Promise.all([
            verifyProject({
              ...baseVerifyOpts,
              jsx: { ...(cli.entry !== undefined ? { entry: cli.entry } : {}), files: skipStatic ? [] : scan.files, readFile: snapshot.readFile },
            }),
            skipFormal ? Promise.resolve(EMPTY_AUDIT) : runFormalVerifiers(formalOpts),
            extractTask(),
            deepTask(),
          ])

      const [fuzzRes, crawlRes, standaloneProveRes] = await Promise.all([fuzzTask(), crawlTask(), proveStandaloneTask()])
      if (standaloneProveRes.cancelled || crawlRes?.status === "cancelled") return EXIT_CANCELLED
      if (crawlRes?.status === "skipped-needs-chromium") crawlMissingChromium = isStrict(cli) || cli.strictLayout || cli.engine === "chromium"
      if (crawlRes?.status === "completed") crawlHtml = { engine: crawlRes.engine, geometry: crawlRes.geometry, ...(crawlRes.crawl !== undefined ? { crawl: crawlRes.crawl } : {}) }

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

    if (cli.rules.length > 0) findings = findings.filter((f) => matchesRulePatterns(f.code, cli.rules))
    if (cli.updateBaseline !== undefined)
      process.stderr.write(`Updated baseline ${cli.updateBaseline} with ${writeBaselineFile(cli.updateBaseline, findings, scan.rootDir)} fingerprint(s).\n`)
    if (baselineSet !== undefined) {
      const res = applyBaseline(findings, baselineSet, scan.rootDir)
      findings = res.kept
      if (res.suppressed > 0)
        trustBoundary.push({
          surface: "Baseline suppression",
          reason: `Suppressed ${res.suppressed} finding(s) matching ${cli.baseline}.`,
          mitigation: "Run without --baseline to inspect full backlog.",
        })
    }
    if (scan.capHit === "max-files" || scan.capHit === "max-duration" || deadline.didTimeout()) {
      const capKind = deadline.didTimeout() ? "max-duration" : scan.capHit
      findings.push({
        severity: "inconclusive",
        code: `cap/${capKind}`,
        location: target,
        message: `Scan stopped early after hitting --${capKind} cap (${scan.files.length} file(s) scanned).`,
      })
    }
    if (cli.skip.size > 0)
      trustBoundary.push({
        surface: "Skipped check steps",
        reason: `Skipped: ${[...cli.skip].sort().join(", ")}.`,
        mitigation: "Run without --skip / --no-* for full single-pass verification.",
      })
    if (onlyFiles !== undefined && scopeLabel !== undefined)
      trustBoundary.push({
        surface: `Incremental ${scopeLabel} filter`,
        reason: `Scoped checks to ${onlyFiles.size} changed file(s).`,
        mitigation: "Run without --changed/--staged/--since for full-repository verification.",
      })
    if (loaded.path !== undefined)
      trustBoundary.push({
        surface: "Loaded configuration",
        reason: `Using ${relative(scan.rootDir, loaded.path) || loaded.path} (profile=${cli.profile}).`,
        mitigation: "Pass --no-config to run recommended defaults only.",
      })
    if (cli.fix) {
      const fixRes = applyAutofixes(findings, { baseDir: scan.rootDir, dryRun: cli.dryRun })
      process.stderr.write(`Auto-fix (${cli.dryRun ? "dry-run" : "applied"}): ${fixRes.appliedCount} edit(s) across ${fixRes.fixedFiles.length} file(s).\n`)
      for (const d of fixRes.diffs) process.stderr.write(`  ${d.file}:${d.line} [${d.code}]\n    - ${d.before.trim()}\n    + ${d.after.trim()}\n`)
    }
    const receipt = createReceipt({ target, proved, trustBoundary, findings })
    const exitCode = crawlMissingChromium
      ? EXIT_USAGE
      : exitCodeForReceipt(
          receipt.passed,
          runnerInconclusive || receipt.inconclusive,
          strict,
          callerSignal.aborted,
          findings.filter((f) => f.severity === "warning").length,
          cli.maxWarnings
        )
    if (cli.html !== undefined) {
      writeHtmlReport(cli.html, {
        title: `Check: ${target}`,
        ...(crawlUrl !== undefined ? { targetUrl: crawlUrl } : {}),
        engine: crawlHtml?.engine ?? "none",
        ...(crawlHtml?.geometry !== undefined ? { geometry: crawlHtml.geometry } : {}),
        ...(crawlHtml?.crawl !== undefined ? { crawl: crawlHtml.crawl } : {}),
        findings,
        proved,
      })
    }
    emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs, baseDir: scan.rootDir })
    return exitCode
  } finally {
    deadline.cleanup()
  }
}
