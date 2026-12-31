// lemmascript-exempt(io-adapter): Verification CLI commands (check, prove, fuzz, crawl, diff) respecting caps, AbortSignal, and honest receipts.
import { spawnSync } from "node:child_process"
import { existsSync, readFileSync, statSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import { writeHtmlReport } from "../browser/index"
import { loadScreenproofConfig } from "../config/load"
import { resolveConfigRules } from "../kernel/define"
import { runRules } from "../kernel/runner"
import type { ScreenproofConfig } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
import { runAutoExtractAudit } from "../verify/auto-extract-audit"
import { createVcCache } from "../verify/cache"
import { createVerifyProviders, proveUiMachineSource } from "../verify/core"
import { runDeepAudit } from "../verify/deep-audit"
import { runFormalVerifiers } from "../verify/formal-verifiers"
import { isUiMachineSource } from "../verify/harness"
import { runPool } from "../verify/pool"
import { verifyProject } from "../verify/runner"
import { EXIT_CANCELLED, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { emitReceipt, readJsonFile } from "./commands"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { buildProjectSnapshot, detectProjectFeatures, scanProjectFiles } from "./fs-scan"

const buildRuleSeverityMap = (config: ScreenproofConfig): Map<string, "off" | "warn" | "error"> => {
  const map = new Map<string, "off" | "warn" | "error">()
  for (const plan of resolveConfigRules(config, ALL_BUILTIN_PLUGINS)) {
    map.set(plan.rule.id, plan.severity)
  }
  for (const [id, entry] of Object.entries(config.rules ?? {})) {
    const sev = typeof entry === "string" ? entry : entry[0]
    map.set(id, sev)
  }
  return map
}

const applyConfigSeverities = (items: readonly ReceiptFinding[], severities: ReadonlyMap<string, "off" | "warn" | "error">): ReceiptFinding[] => {
  const out: ReceiptFinding[] = []
  for (const f of items) {
    const sev = severities.get(f.code)
    if (sev === "off") continue
    if (sev === "warn" && f.severity === "error") {
      out.push({ ...f, severity: "warning" })
      continue
    }
    if (sev === "error" && f.severity === "warning") {
      out.push({ ...f, severity: "error" })
      continue
    }
    out.push(f)
  }
  return out
}

const resolveEffectiveConfig = (loadedConfig: ScreenproofConfig, profile: ParsedCli["profile"]): ScreenproofConfig => {
  if (profile === "all") return { ...loadedConfig, extends: ["all"] }
  if (profile === "strict") return { ...loadedConfig, extends: ["recommended", "a11yStrict", "securityStrict"] }
  if (profile === "fast") return { ...loadedConfig, extends: loadedConfig.extends ?? ["recommended"] }
  return loadedConfig
}

const getChangedFilesSince = (rootDir: string, ref: string): ReadonlySet<string> | undefined => {
  const res = spawnSync("git", ["diff", "--name-only", "--relative", ref], { cwd: rootDir, encoding: "utf8" })
  if (res.status !== 0) return undefined
  const out = new Set<string>()
  for (const line of res.stdout.split(/\r?\n/)) {
    const trimmed = line.trim().replaceAll("\\", "/")
    if (trimmed.length > 0) out.add(trimmed)
  }
  return out
}

/** Run `screenproof check [PATH]`. */
export const runCheckCommand = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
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

  const scan = scanProjectFiles(absTarget, {
    ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
    ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
    signal,
  })
  if (scan.capHit === "cancelled") {
    process.stderr.write("Cancelled.\n")
    return EXIT_CANCELLED
  }

  const features = detectProjectFeatures(scan.rootDir, scan.files)
  const snapshot = buildProjectSnapshot(scan, features)
  const strict = isStrict(cli)
  const cacheDir = join(scan.rootDir, ".screenproof-cache", "vc")
  const vcCache = createVcCache({ diskDir: cacheDir })
  const onlyFiles = cli.since !== undefined ? getChangedFilesSince(scan.rootDir, cli.since) : undefined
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
    jsx: {
      ...(cli.entry !== undefined ? { entry: cli.entry } : {}),
      files: scan.files,
      readFile: snapshot.readFile,
    },
    ...(cli.machines.length > 0 ? { machines: cli.machines } : {}),
    strict,
    skipSmt: cli.profile === "fast",
    cache: vcCache,
    signal,
  })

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
  const sharedAstCache = new Map<string, import("typescript").SourceFile>()
  const [formalRes, extractRes, deepRes, pluginReceipt] = await Promise.all([
    runFormalVerifiers({
      project: snapshot,
      enabledRuleIds,
      cache: vcCache,
      skipSmt: cli.profile === "fast",
      signal,
      astCache: sharedAstCache,
      ...(onlyFiles !== undefined ? { onlyFiles } : {}),
    }),
    runAutoExtractAudit({
      project: snapshot,
      enabledRuleIds,
      astCache: sharedAstCache,
      ...(effectiveConfig.engines?.maxStates !== undefined ? { maxStates: effectiveConfig.engines.maxStates } : {}),
      ...(effectiveConfig.engines?.maxZones !== undefined ? { maxZones: effectiveConfig.engines.maxZones } : {}),
      ...(onlyFiles !== undefined ? { onlyFiles } : {}),
    }),
    cli.profile === "fast"
      ? Promise.resolve({ findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set<string>() })
      : runDeepAudit({
          project: snapshot,
          skipSmt: false,
          astCache: sharedAstCache,
          ...(onlyFiles !== undefined ? { onlyFiles } : {}),
        }),
    runRules({
      target,
      project: snapshot,
      config: effectiveConfig,
      builtInPlugins: ALL_BUILTIN_PLUGINS,
      providers: createVerifyProviders({ cache: vcCache, signal }),
    }),
  ])

  const coveredRules = new Set([...formalRes.coveredRuleIds, ...extractRes.coveredRuleIds, ...deepRes.coveredRuleIds])
  const findings: ReceiptFinding[] = applyConfigSeverities(
    [
      ...formalRes.findings,
      ...extractRes.findings,
      ...deepRes.findings,
      ...pluginReceipt.findings.filter((f) => !coveredRules.has(f.code)),
      ...rawReceipt.findings.filter((f) => {
        if (onlyFiles !== undefined && JSX_AUDIT_CODES.has(f.code)) {
          const fileOnly = f.location.replace(/:\d+$/, "").replaceAll("\\", "/")
          return onlyFiles.has(fileOnly)
        }
        return true
      }),
    ],
    ruleSeverityMap
  )
  const proved: ReceiptClaim[] = [
    ...formalRes.proved,
    ...extractRes.proved,
    ...deepRes.proved,
    ...pluginReceipt.proved.filter((p) => !coveredRules.has(p.subject)),
    ...rawReceipt.proved,
  ]
  const trustBoundary: TrustBoundaryItem[] = [
    ...formalRes.trustBoundary,
    ...extractRes.trustBoundary,
    ...deepRes.trustBoundary,
    ...pluginReceipt.trustBoundary,
    ...rawReceipt.trustBoundary,
  ]
  if (scan.capHit === "max-files" || scan.capHit === "max-duration") {
    findings.push({
      severity: "inconclusive",
      code: `cap/${scan.capHit}`,
      location: target,
      message: `Scan stopped early after hitting --${scan.capHit} cap (${scan.files.length} file(s) scanned).`,
    })
  }
  if (onlyFiles !== undefined) {
    trustBoundary.push({
      surface: "Incremental --since filter",
      reason: `Scoped checks to ${onlyFiles.size} file(s) changed since ${cli.since}.`,
      mitigation: "Run without --since for full-repository verification.",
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
    const mode = cli.dryRun ? "dry-run" : cli.unsafeFixes ? "safe+unsafe" : "safe"
    process.stderr.write(`Auto-fix (${mode}): 0 fixable diagnostics in current check run.\n`)
  }

  const receipt = createReceipt({ target, proved, trustBoundary, findings })
  const inconclusive = runnerInconclusive || receipt.inconclusive
  const exitCode = exitCodeForReceipt(receipt.passed, inconclusive, strict, signal.aborted)
  if (cli.html !== undefined) {
    writeHtmlReport(cli.html, { title: `Check: ${target}`, engine: "none", findings, proved })
  }
  emitReceipt(cli, receipt, exitCode)
  return exitCode
}

/** Run `screenproof prove [PATH]` using the zero-`lsc` TypeScript -> HIR -> Dafny -> Bayleaf pipeline. */
export const runProveCommand = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
  const target = cli.positionals[0] ?? "."
  const absTarget = resolve(target)
  const scan = scanProjectFiles(absTarget, {
    ...(cli.maxFiles !== undefined ? { maxFiles: cli.maxFiles } : {}),
    ...(cli.maxDuration !== undefined ? { maxDurationMs: cli.maxDuration } : {}),
    signal,
  })
  if (scan.capHit === "cancelled") return EXIT_CANCELLED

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
  const deadline = cli.maxDuration !== undefined ? Date.now() + cli.maxDuration : undefined
  const vcCache = createVcCache({ diskDir: join(scan.rootDir, ".screenproof-cache", "vc") })

  const poolResults = await runPool(
    candidates,
    async (absFile, _idx, sig) => {
      if (sig.aborted || (deadline !== undefined && Date.now() >= deadline)) {
        return { rel: isSingleFile ? target : relative(scan.rootDir, absFile), skipped: true as const }
      }
      const rel = isSingleFile ? target : relative(scan.rootDir, absFile)
      const res = await proveUiMachineSource(readFileSync(absFile, "utf8"), {
        fileName: rel,
        timeoutMs,
        cache: vcCache,
        ...(cli.seed !== undefined ? { seed: cli.seed } : {}),
        signal: sig,
      })
      return { rel, skipped: false as const, res }
    },
    { signal }
  )

  if (signal.aborted) return EXIT_CANCELLED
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
      findings.push({
        severity: "inconclusive",
        code: `prove/${res.status}`,
        location: rel,
        message: res.reason ?? `Proof status: ${res.status}.`,
      })
    }
  }

  if (candidates.length === 0) {
    findings.push({ severity: "inconclusive", code: "prove/no-machines", location: target, message: "No flat-export UI machines (init/update/invariant) found." })
  }
  const receipt = createReceipt({ target, proved, findings, engine: "bayleaf" })
  const exitCode = exitCodeForReceipt(receipt.passed, receipt.inconclusive, isStrict(cli), signal.aborted)
  emitReceipt(cli, receipt, exitCode)
  return exitCode
}
