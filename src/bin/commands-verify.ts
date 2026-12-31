// lemmascript-exempt(io-adapter): Verification CLI commands (check, prove) with AbortSignal deadlines, override severities, autofix, baselines, and out-of-repo VC cache.
import { existsSync, readFileSync, statSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import { writeHtmlReport } from "../browser/index"
import { loadScreenproofConfig } from "../config/load"
import { resolveConfigRules, resolveFileRuleSeverities } from "../kernel/define"
import { runRules } from "../kernel/runner"
import type { PresetName, ScreenproofConfig } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
import { applyAutofixes } from "../verify/autofix"
import { runAutoExtractAudit } from "../verify/auto-extract-audit"
import { createVcCache, resolveDefaultVcCacheDir } from "../verify/cache"
import { createVerifyProviders, proveUiMachineSource } from "../verify/core"
import { runDeepAudit } from "../verify/deep-audit"
import { runFormalVerifiers } from "../verify/formal-verifiers"
import { isUiMachineSource } from "../verify/harness"
import { runPool } from "../verify/pool"
import { verifyProject } from "../verify/runner"
import { EXIT_CANCELLED, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { emitReceipt, readJsonFile } from "./commands"
import { applyBaseline, createDeadlineSignal, getGitChangedFiles, loadBaselineFingerprints, matchesRulePatterns, writeBaselineFile } from "./commands-doctor"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { parseFindingLocation } from "./format"
import { buildProjectSnapshot, detectProjectFeatures, scanProjectFiles } from "./fs-scan"

const EMPTY_SEVERITIES: ReadonlyMap<string, "off" | "warn" | "error"> = new Map()
const JSX_AUDIT_CODES = new Set([
  "non-control-click",
  "dangerous-html",
  "javascript-url",
  "branch-budget",
  "dead-component",
  "forbidden-import",
  "leaked-secret",
  "inline-script",
  "missing-csp",
])

const buildRuleSeverityMap = (config: ScreenproofConfig): Map<string, "off" | "warn" | "error"> => {
  const map = new Map<string, "off" | "warn" | "error">()
  for (const plan of resolveConfigRules(config, ALL_BUILTIN_PLUGINS)) map.set(plan.rule.id, plan.severity)
  for (const [id, entry] of Object.entries(config.rules ?? {})) map.set(id, typeof entry === "string" ? entry : entry[0])
  return map
}

const applyConfigSeverities = (items: readonly ReceiptFinding[], config: ScreenproofConfig, baseSeverities: ReadonlyMap<string, "off" | "warn" | "error">): ReceiptFinding[] => {
  const out: ReceiptFinding[] = []
  for (const f of items) {
    const filePath = parseFindingLocation(f.location).file
    const effective = resolveFileRuleSeverities(config, filePath, baseSeverities)
    const explicit = resolveFileRuleSeverities(config, filePath, EMPTY_SEVERITIES)
    const sev = effective.get(f.code)
    if (sev === "off") continue
    if (sev === "warn" && f.severity === "error") {
      out.push({ ...f, severity: "warning" })
      continue
    }
    if (explicit.get(f.code) === "error" && f.severity === "warning") {
      out.push({ ...f, severity: "error" })
      continue
    }
    out.push(f)
  }
  return out
}

const resolveEffectiveConfig = (loadedConfig: ScreenproofConfig, profile: ParsedCli["profile"]): ScreenproofConfig => {
  const baseExtends: readonly PresetName[] = loadedConfig.extends ?? ["recommended"]
  if (profile === "all") return { ...loadedConfig, extends: ["all"] }
  if (profile === "strict") {
    const merged = [...new Set<PresetName>([...baseExtends, "a11yStrict", "securityStrict"])]
    return { ...loadedConfig, extends: merged }
  }
  return { ...loadedConfig, extends: baseExtends }
}

const resolveCache = (cli: ParsedCli, rootDir: string) => {
  if (cli.noCache) return undefined
  const diskDir = cli.cacheDir !== undefined ? resolve(cli.cacheDir) : resolveDefaultVcCacheDir(rootDir)
  return createVcCache({ diskDir })
}

const scopeFiles = (cli: ParsedCli, rootDir: string): { readonly onlyFiles?: ReadonlySet<string>; readonly label?: string } => {
  if (cli.staged) return { onlyFiles: getGitChangedFiles(rootDir, "staged"), label: "--staged" }
  if (cli.changed) return { onlyFiles: getGitChangedFiles(rootDir, "changed"), label: "--changed" }
  if (cli.since !== undefined) return { onlyFiles: getGitChangedFiles(rootDir, { since: cli.since }), label: `--since ${cli.since}` }
  return {}
}

/** Run `screenproof check [PATH]`. */
export const runCheckCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  const startMs = performance.now()
  const target = cli.positionals[0] ?? "."
  const absTarget = resolve(target)
  const isSingleFile = existsSync(absTarget) && statSync(absTarget).isFile()
  const configSearchDir = isSingleFile ? resolve(absTarget, "..") : absTarget
  const explicitConfigAbs = cli.config !== undefined ? resolve(process.cwd(), cli.config) : undefined
  if (!cli.noConfig && explicitConfigAbs !== undefined && !existsSync(explicitConfigAbs)) {
    process.stderr.write(`Config file not found: ${cli.config}\n`)
    return EXIT_USAGE
  }
  let loaded
  try {
    loaded = await loadScreenproofConfig(configSearchDir, {
      ...(explicitConfigAbs !== undefined ? { configPath: explicitConfigAbs } : {}),
      noConfig: cli.noConfig,
    })
    if (!cli.noConfig && explicitConfigAbs === undefined && loaded.path === undefined && configSearchDir !== process.cwd()) {
      loaded = await loadScreenproofConfig(process.cwd(), { noConfig: false })
    }
  } catch (err: unknown) {
    process.stderr.write(`Config error: ${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }

  let chart: Statechart | undefined
  if (cli.statechart !== undefined) {
    try {
      chart = readJsonFile<Statechart>(cli.statechart)
    } catch (err: unknown) {
      process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
      return EXIT_USAGE
    }
  }

  let baselineSet: ReadonlySet<string> | undefined
  if (cli.baseline !== undefined) {
    try {
      baselineSet = loadBaselineFingerprints(cli.baseline)
    } catch (err: unknown) {
      process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
      return EXIT_USAGE
    }
  }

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
    const skipSmt = cli.profile === "fast"
    const effectiveConfig = resolveEffectiveConfig(loaded.config, cli.profile)
    const ruleSeverityMap = buildRuleSeverityMap(effectiveConfig)
    const enabledRuleIds = new Set(
      resolveConfigRules(effectiveConfig, ALL_BUILTIN_PLUGINS)
        .filter((p) => p.severity !== "off")
        .map((p) => p.rule.id)
    )

    const { receipt: rawReceipt, inconclusive: runnerInconclusive } = await verifyProject({
      dir: scan.rootDir,
      ...(chart !== undefined ? { statechart: chart } : {}),
      jsx: { ...(cli.entry !== undefined ? { entry: cli.entry } : {}), files: scan.files, readFile: snapshot.readFile },
      ...(cli.machines.length > 0 ? { machines: cli.machines } : {}),
      strict: false,
      skipSmt,
      noCache: cli.noCache,
      ...(cli.cacheDir !== undefined ? { cacheDir: resolve(cli.cacheDir) } : {}),
      ...(vcCache !== undefined ? { cache: vcCache } : {}),
      signal: deadline.signal,
    })

    const sharedAstCache = new Map<string, import("typescript").SourceFile>()
    const cfgRules = effectiveConfig.rules ?? {}
    const deepEnabledRuleIds = new Set(
      ["deep/react", "deep/security", "deep/concurrency", "deep/systems", "deep/jank"].filter(
        (p) => cfgRules["deep/*"] !== "off" && cfgRules["deep"] !== "off" && cfgRules[p] !== "off" && cfgRules[`${p}/*`] !== "off"
      )
    )
    const [formalRes, extractRes, deepRes] = await Promise.all([
      runFormalVerifiers({
        project: snapshot,
        enabledRuleIds,
        ...(vcCache ? { cache: vcCache } : {}),
        skipSmt,
        signal: deadline.signal,
        astCache: sharedAstCache,
        ...(onlyFiles ? { onlyFiles } : {}),
      }),
      runAutoExtractAudit({
        project: snapshot,
        enabledRuleIds,
        astCache: sharedAstCache,
        ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
        ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
        ...(onlyFiles ? { onlyFiles } : {}),
      }),
      skipSmt
        ? Promise.resolve({ findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set<string>() })
        : runDeepAudit({
            project: snapshot,
            skipSmt: false,
            astCache: sharedAstCache,
            enabledRuleIds: deepEnabledRuleIds,
            ...(vcCache ? { cache: vcCache } : {}),
            signal: deadline.signal,
            ...(onlyFiles ? { onlyFiles } : {}),
          }),
    ])

    const coveredRules = new Set([...formalRes.coveredRuleIds, ...extractRes.coveredRuleIds, ...deepRes.coveredRuleIds])
    const offOverrides = Object.fromEntries([...coveredRules].map((id) => [id, "off" as const]))
    const pluginConfig: ScreenproofConfig = { ...effectiveConfig, rules: { ...effectiveConfig.rules, ...offOverrides } }
    const pluginReceipt = deadline.signal.aborted
      ? { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[], trustBoundary: [] as TrustBoundaryItem[] }
      : await runRules({
          target,
          project: snapshot,
          config: pluginConfig,
          builtInPlugins: ALL_BUILTIN_PLUGINS,
          providers: createVerifyProviders({ ...(vcCache !== undefined ? { cache: vcCache } : {}), signal: deadline.signal }),
        })

    let findings: ReceiptFinding[] = applyConfigSeverities(
      [
        ...formalRes.findings,
        ...extractRes.findings,
        ...deepRes.findings,
        ...pluginReceipt.findings,
        ...rawReceipt.findings.filter((f) => {
          if (onlyFiles !== undefined && JSX_AUDIT_CODES.has(f.code)) {
            const fileOnly = parseFindingLocation(f.location).file.replaceAll("\\", "/")
            return onlyFiles.has(fileOnly)
          }
          return true
        }),
      ],
      effectiveConfig,
      ruleSeverityMap
    )

    if (cli.rules.length > 0) findings = findings.filter((f) => matchesRulePatterns(f.code, cli.rules))

    const proved: ReceiptClaim[] = [...formalRes.proved, ...extractRes.proved, ...deepRes.proved, ...pluginReceipt.proved, ...rawReceipt.proved]
    const trustBoundary: TrustBoundaryItem[] = [
      ...formalRes.trustBoundary,
      ...extractRes.trustBoundary,
      ...deepRes.trustBoundary,
      ...pluginReceipt.trustBoundary,
      ...rawReceipt.trustBoundary,
    ]

    if (cli.updateBaseline !== undefined) {
      const written = writeBaselineFile(cli.updateBaseline, findings, scan.rootDir)
      process.stderr.write(`Updated baseline ${cli.updateBaseline} with ${written} fingerprint(s).\n`)
    }
    if (baselineSet !== undefined) {
      const res = applyBaseline(findings, baselineSet, scan.rootDir)
      findings = res.kept
      if (res.suppressed > 0) {
        trustBoundary.push({
          surface: "Baseline suppression",
          reason: `Suppressed ${res.suppressed} finding(s) matching ${cli.baseline}.`,
          mitigation: "Run without --baseline to inspect full backlog.",
        })
      }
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
    if (onlyFiles !== undefined && scopeLabel !== undefined) {
      trustBoundary.push({
        surface: `Incremental ${scopeLabel} filter`,
        reason: `Scoped checks to ${onlyFiles.size} changed file(s).`,
        mitigation: "Run without --changed/--staged/--since for full-repository verification.",
      })
    }
    if (loaded.path !== undefined) {
      trustBoundary.push({
        surface: "Loaded configuration",
        reason: `Using ${relative(scan.rootDir, loaded.path) || loaded.path} (profile=${cli.profile}).`,
        mitigation: "Pass --no-config to run recommended defaults only.",
      })
    }
    if (cli.fix) {
      const fixRes = applyAutofixes(findings, { baseDir: scan.rootDir, dryRun: cli.dryRun })
      const mode = cli.dryRun ? "dry-run" : "applied"
      process.stderr.write(`Auto-fix (${mode}): ${fixRes.appliedCount} edit(s) across ${fixRes.fixedFiles.length} file(s).\n`)
      for (const d of fixRes.diffs) {
        process.stderr.write(`  ${d.file}:${d.line} [${d.code}]\n    - ${d.before.trim()}\n    + ${d.after.trim()}\n`)
      }
    }

    const receipt = createReceipt({ target, proved, trustBoundary, findings })
    const warningCount = findings.filter((f) => f.severity === "warning").length
    const inconclusive = runnerInconclusive || receipt.inconclusive
    const exitCode = exitCodeForReceipt(receipt.passed, inconclusive, strict, callerSignal.aborted, warningCount, cli.maxWarnings)
    if (cli.html !== undefined) {
      writeHtmlReport(cli.html, { title: `Check: ${target}`, engine: "none", findings, proved })
    }
    emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs, baseDir: scan.rootDir })
    return exitCode
  } finally {
    deadline.cleanup()
  }
}

/** Run `screenproof prove [PATH]` using the zero-`lsc` TypeScript -> HIR -> Dafny -> Bayleaf pipeline. */
export const runProveCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  const startMs = performance.now()
  const target = cli.positionals[0] ?? "."
  const absTarget = resolve(target)
  const deadline = createDeadlineSignal(callerSignal, cli.maxDuration)
  try {
    const scan = scanProjectFiles(absTarget, {
      ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
      ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
      signal: deadline.signal,
    })
    if (callerSignal.aborted) return EXIT_CANCELLED

    const isSingleFile = existsSync(absTarget) && statSync(absTarget).isFile()
    const candidates = isSingleFile
      ? [absTarget]
      : scan.files
          .filter((rel) => /\.(?:ts|tsx)$/.test(rel))
          .map((rel) => join(scan.rootDir, rel))
          .filter((abs) => isUiMachineSource(readFileSync(abs, "utf8")))

    const proved: ReceiptClaim[] = []
    const findings: ReceiptFinding[] = []
    const timeoutMs = cli.maxDuration ?? 10_000
    const vcCache = resolveCache(cli, scan.rootDir)

    const runOne = async (absFile: string, _idx: number, sig: AbortSignal) => {
      const rel = isSingleFile ? target : relative(scan.rootDir, absFile)
      if (sig.aborted) return { rel, skipped: true as const }
      const res = await proveUiMachineSource(readFileSync(absFile, "utf8"), {
        fileName: rel,
        timeoutMs,
        ...(vcCache ? { cache: vcCache } : {}),
        ...(cli.seed !== undefined ? { seed: cli.seed } : {}),
        signal: sig,
      })
      return { rel, skipped: false as const, res }
    }
    const poolResults = await runPool(candidates, runOne, { signal: deadline.signal }).catch((err: unknown) => {
      if (callerSignal.aborted) return "cancelled" as const
      if (!deadline.signal.aborted) throw err
      findings.push({ severity: "inconclusive", code: "cap/max-duration", location: target, message: "Proof run hit --max-duration cap." })
      return []
    })
    if (poolResults === "cancelled" || callerSignal.aborted) return EXIT_CANCELLED
    for (const item of poolResults) {
      if (item.skipped) {
        findings.push({ severity: "inconclusive", code: "cap/max-duration", location: target, message: "Proof run hit --max-duration cap." })
        continue
      }
      const { rel, res } = item
      if (res.ok && res.level === "smt-proved" && res.receipt !== undefined) {
        proved.push({ subject: rel, property: "Invariant preservation", level: "smt-proved", detail: `Proved via Bayleaf (${res.backendUsed ?? "auto"}).` })
      } else if (res.status === "refuted" || res.status === "vacuous") {
        findings.push({
          severity: "error",
          code: `prove/${res.status}`,
          location: rel,
          message: res.reason ?? `Proof ${res.status}.`,
          ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
        })
      } else {
        findings.push({ severity: "inconclusive", code: `prove/${res.status}`, location: rel, message: res.reason ?? `Proof status: ${res.status}.` })
      }
    }

    if (candidates.length === 0) {
      findings.push({ severity: "inconclusive", code: "prove/no-machines", location: target, message: "No flat-export UI machines (init/update/invariant) found." })
    }
    const receipt = createReceipt({ target, proved, findings, engine: "bayleaf" })
    const warningCount = findings.filter((f) => f.severity === "warning").length
    const exitCode = exitCodeForReceipt(receipt.passed, receipt.inconclusive, isStrict(cli), callerSignal.aborted, warningCount, cli.maxWarnings)
    emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs, baseDir: scan.rootDir })
    return exitCode
  } finally {
    deadline.cleanup()
  }
}
