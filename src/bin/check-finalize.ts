import { dedupeExactFindings } from "../receipt-findings"
// Receipt finalization, library/baseline filtering, autofix diffing, HTML report, and stdout emission for `screenproof check`.
import { isAbsolute, relative } from "node:path"
import { writeHtmlReport, type CrawlReport, type GeometryReport, type LaunchedEngineKind } from "../browser/index"
import type { ScreenproofConfig } from "../kernel/types"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import { applyAutofixes, formatUnifiedAutofixDiff } from "../verify/autofix"
import { originPolicy } from "../verify/cross-origin/options"
import { formatAgentReceiptOutput } from "./agent-output"
import { appendCheckMetadata, resolveProjectMode, suppressLibraryFindings } from "./check-config"
import { EXIT_USAGE, type ParsedCli } from "./cli-args"
import { writeReceiptFile } from "./commands"
import { applyBaseline, matchesRulePatterns, writeBaselineFile } from "./commands-doctor"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { isValidHttpUrl } from "../standard/crawl-probe"
import { formatReceiptOutput, type OutputFormat } from "./format"
import type { ScanCoverage } from "./scan-coverage"
import { listDetectedFrameworks, type ProjectFeatures } from "./fs-scan"

type LoadedCfg = Parameters<typeof appendCheckMetadata>[6]

export interface FinalizeCheckInput {
  readonly cli: ParsedCli
  readonly target: string
  readonly rootDir: string
  readonly fileCount: number
  readonly coverage?: ScanCoverage
  readonly scanFailures?: readonly ReceiptFinding[]
  readonly capHit: "max-files" | "max-duration" | "cancelled" | undefined
  readonly didTimeout: boolean
  readonly loaded: LoadedCfg
  readonly effectiveConfig: ScreenproofConfig
  readonly features: ProjectFeatures
  readonly onlyFiles: ReadonlySet<string> | undefined
  readonly scopeLabel: string | undefined
  readonly baselineSet: ReadonlySet<string> | undefined
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly discoveredWarnings: readonly string[]
  readonly runnerInconclusive: boolean
  readonly crawlMissingChromium: boolean
  readonly crawlUrl: string | undefined
  readonly crawlHtml: { readonly geometry?: GeometryReport; readonly crawl?: CrawlReport; readonly engine?: LaunchedEngineKind } | undefined
  readonly sources?: ReadonlyMap<string, string>
  readonly callerAborted: boolean
  readonly startMs: number
}

const pushSuppressionNote = (trust: TrustBoundaryItem[], surface: string, suppressed: number, reason: string, mitigation: string): void => {
  if (suppressed > 0) trust.push({ surface, reason, mitigation })
}

const originOptions = (config: ScreenproofConfig) => {
  const entry = config.rules?.["core/postmessage-sandbox"]
  const allowedOrigins = originPolicy(typeof entry === "string" ? undefined : entry?.[1])
  return allowedOrigins === undefined ? {} : { allowedOrigins }
}

const writeAutofixOutput = async (input: FinalizeCheckInput, findings: readonly ReceiptFinding[]): Promise<number | undefined> => {
  const { cli, rootDir, sources } = input
  if (!cli.fix) return undefined
  if (input.didTimeout || input.capHit || input.callerAborted) {
    process.stderr.write("Auto-fix skipped because analysis was interrupted.\n")
    return 0
  }
  const fixRes = await applyAutofixes(
    findings.filter((f) => f.severity !== "inconclusive"),
    { baseDir: rootDir, dryRun: cli.dryRun, ...(sources === undefined ? {} : { sources }), ...originOptions(input.effectiveConfig) }
  )
  process.stderr.write(`Auto-fix (${cli.dryRun ? "dry-run" : "applied"}): ${fixRes.appliedCount} edit(s) across ${fixRes.fixedFiles.length} file(s).\n`)
  if (cli.diff) {
    const stream = cli.json || cli.agent || (cli.format !== undefined && cli.format !== "pretty") ? process.stderr : process.stdout
    stream.write(formatUnifiedAutofixDiff(fixRes.diffs))
    return fixRes.appliedCount
  }
  for (const d of fixRes.diffs) process.stderr.write(`  ${d.file}:${d.line} [${d.code}]\n    - ${d.before.trim()}\n    + ${d.after.trim()}\n`)
  return fixRes.appliedCount
}

const maybeWriteHtml = (
  cli: ParsedCli,
  target: string,
  crawlUrl: string | undefined,
  crawlHtml: FinalizeCheckInput["crawlHtml"],
  findings: readonly ReceiptFinding[],
  proved: readonly ReceiptClaim[]
): void => {
  if (cli.html === undefined) return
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

const warningTrustItems = (warnings: readonly string[]): TrustBoundaryItem[] =>
  warnings.map((reason) => ({
    surface: "plugin-discovery",
    reason,
    mitigation: "Fix or disable the package's screenproof export, or set autoDiscoverPlugins: false.",
  }))

const prefixAgentLocations = (findings: ReceiptFinding[], rootDir: string): { readonly findings: ReceiptFinding[]; readonly baseDir: string } => {
  const cwd = process.cwd()
  const rel = relative(cwd, rootDir).replaceAll("\\", "/")
  if (rel.length === 0 || rel.startsWith("..") || isAbsolute(rel)) return { findings, baseDir: rootDir }
  const prefixed = findings.map((f) => {
    if (isValidHttpUrl(f.location) || isAbsolute(f.location) || f.location.startsWith(`${rel}/`)) return f
    return { ...f, location: `${rel}/${f.location}` }
  })
  return { findings: prefixed, baseDir: cwd }
}

const applyFilters = (input: FinalizeCheckInput, mode: "app" | "library", trust: TrustBoundaryItem[]): ReceiptFinding[] => {
  const libFiltered = suppressLibraryFindings(input.findings, mode, input.rootDir)
  pushSuppressionNote(
    trust,
    "Library mode",
    libFiltered.suppressed,
    `Suppressed ${libFiltered.suppressed} app-entry-only finding(s).`,
    "Run without --library to enforce app-entry checks."
  )
  let findings: ReceiptFinding[] = dedupeExactFindings(libFiltered.kept)
  if (input.cli.rules.length > 0) findings = findings.filter((f) => f.meta?.analysisFailure === true || matchesRulePatterns(f.code, input.cli.rules))
  if (input.cli.updateBaseline !== undefined && !(input.cli.fix && !input.cli.dryRun)) {
    process.stderr.write(`Updated baseline ${input.cli.updateBaseline} with ${writeBaselineFile(input.cli.updateBaseline, findings, input.rootDir)} fingerprint(s).\n`)
  }
  if (input.baselineSet !== undefined) {
    const res = applyBaseline(findings, input.baselineSet, input.rootDir)
    findings = res.kept
    pushSuppressionNote(
      trust,
      "Baseline suppression",
      res.suppressed,
      `Suppressed ${res.suppressed} finding(s) matching ${input.cli.baseline}.`,
      "Run without --baseline to inspect full backlog."
    )
  }
  if (input.scanFailures?.length) findings.push(...input.scanFailures)
  return findings
}

const KNOWN_FRAMEWORK_PREFIXES: readonly string[] = ["react", "expo", "vue", "svelte", "solid", "angular", "nextjs", "http", "db", "prisma", "effect", "node", "web"]

const collectActiveFrameworks = (base: readonly string[], findings: readonly ReceiptFinding[]): readonly string[] => {
  const seen = new Set<string>(base)
  for (const f of findings) {
    for (const fw of KNOWN_FRAMEWORK_PREFIXES) {
      if (f.code.startsWith(`${fw}/`)) seen.add(fw)
    }
  }
  return [...seen].sort((a, b) => a.localeCompare(b))
}

const computeFixableKeys = async (findings: readonly ReceiptFinding[], baseDir: string, suppressFixHint: boolean, config: ScreenproofConfig): Promise<ReadonlySet<string>> => {
  if (suppressFixHint) return new Set()
  return (
    await applyAutofixes(
      findings.filter((f) => f.severity !== "inconclusive"),
      { baseDir, dryRun: true, ...originOptions(config) }
    )
  ).fixableKeys
}

const SECURITY_INCONCLUSIVE_EXACT: ReadonlySet<string> = new Set([
  "nextjs/server-action-auth",
  "nextjs/route-handler-auth",
  "nextjs/cache-tenant-isolation",
  "http/unauthenticated-mutation",
  "http/ssrf-url-bypass",
  "http/path-traversal-bypass",
  "db/toctou-double-spend",
  "db/webhook-non-idempotent",
  "prisma/find-then-create-race",
  "prisma/tenant-scope-missing",
  "core/postmessage-sandbox",
  "core/proto-clobber",
])

const SECURITY_INCONCLUSIVE_PREFIXES: readonly string[] = ["tenant-purge/", "perm/", "rsc/"]

/** Return true when an inconclusive finding belongs to a security rule that must fail closed by default. */
export const isSecurityInconclusive = (finding: ReceiptFinding): boolean => {
  if (finding.severity !== "inconclusive") return false
  if (SECURITY_INCONCLUSIVE_EXACT.has(finding.code)) return true
  const code = finding.code.startsWith("deep/security/") ? finding.code.slice("deep/security/".length) : finding.code
  return SECURITY_INCONCLUSIVE_PREFIXES.some((prefix) => code.startsWith(prefix))
}

const stripInconclusiveProofLevel = (items: readonly ReceiptFinding[]): ReceiptFinding[] =>
  items.map((f) => {
    if (f.severity !== "inconclusive" || f.level !== "static-ir-proved") return f
    const copy: { -readonly [K in keyof ReceiptFinding]: ReceiptFinding[K] } = { ...f }
    delete copy.level
    return copy
  })

const extractClaimRuleId = (claim: ReceiptClaim): string | undefined => {
  if (claim.ruleId) return claim.ruleId
  if (claim.subject === "jsx-audit") return "jsx-audit"
  if (claim.subject.startsWith("statechart:")) return "core/statechart"
  if (claim.property.startsWith("ts-dafny ") || claim.property === "Native //@ contract verification") return "ts/contract-violation"
  const propPrefix = /^([a-z0-9-]+\/[a-z0-9./-]+)(?::|\s|$)/i.exec(claim.property)?.[1]
  if (propPrefix !== undefined) return propPrefix
  if (/^[a-z0-9-]+\/[a-z0-9./-]+$/i.test(claim.subject)) return claim.subject
  return undefined
}

const filterProvedByRules = (proved: readonly ReceiptClaim[], patterns: readonly string[]): readonly ReceiptClaim[] =>
  patterns.length === 0
    ? proved
    : proved.filter((claim) => {
        const ruleId = extractClaimRuleId(claim)
        return ruleId !== undefined && matchesRulePatterns(ruleId, patterns)
      })

/** The caller must rescan rewritten sources before publishing a receipt. */
export const RESCAN_AFTER_FIX = -1

/** Finalize filters, metadata, autofix output, receipt emission, and exit code for `screenproof check`. */
export const finalizeCheckRun = async (input: FinalizeCheckInput): Promise<number> => {
  const mode = resolveProjectMode(input.cli, input.effectiveConfig, input.features)
  const trustBoundary: TrustBoundaryItem[] = [...input.trustBoundary, ...warningTrustItems(input.discoveredWarnings)]
  const filteredFindings = applyFilters(input, mode, trustBoundary)
  const appliedFixCount = await writeAutofixOutput(input, filteredFindings)
  if (appliedFixCount !== undefined && !input.cli.dryRun) {
    if (appliedFixCount > 0) return RESCAN_AFTER_FIX
    if (input.cli.updateBaseline !== undefined)
      process.stderr.write(`Updated baseline ${input.cli.updateBaseline} with ${writeBaselineFile(input.cli.updateBaseline, filteredFindings, input.rootDir)} fingerprint(s).\n`)
  }
  const scopedProved = filterProvedByRules(input.proved, input.cli.rules)
  const agentScoped = input.cli.agent ? prefixAgentLocations(filteredFindings, input.rootDir) : { findings: filteredFindings, baseDir: input.rootDir }
  const findings = stripInconclusiveProofLevel(agentScoped.findings)
  const detectedFrameworks = collectActiveFrameworks(listDetectedFrameworks(input.features), findings)
  appendCheckMetadata(
    input.cli,
    input.target,
    agentScoped.baseDir,
    input.fileCount,
    input.capHit,
    input.didTimeout,
    input.loaded,
    input.onlyFiles,
    input.scopeLabel,
    findings,
    trustBoundary
  )
  const suppressFixHint = appliedFixCount === 0 || input.didTimeout || input.capHit !== undefined || input.callerAborted
  const parseErrorCount = findings.filter((f) => f.code === "core/parse-error").length
  const securityInconclusiveCount = findings.filter(isSecurityInconclusive).length
  const failedCheckCount = parseErrorCount + securityInconclusiveCount
  const receipt = createReceipt({
    target: input.target,
    proved: scopedProved,
    trustBoundary,
    findings,
    ...(failedCheckCount > 0 ? { failedCheckCount } : {}),
  })
  const warnings = findings.filter((f) => f.severity === "warning").length
  const hasHardFailure = parseErrorCount > 0 || findings.some((f) => f.severity === "error")
  const inconclusiveFailure = securityInconclusiveCount > 0 && !hasHardFailure
  const exitCode = input.crawlMissingChromium
    ? EXIT_USAGE
    : exitCodeForReceipt(
        receipt.passed,
        input.runnerInconclusive || receipt.inconclusive,
        isStrict(input.cli),
        input.callerAborted,
        warnings,
        input.cli.maxWarnings,
        inconclusiveFailure
      )
  maybeWriteHtml(input.cli, input.target, input.crawlUrl, input.crawlHtml, findings, scopedProved)
  const durationMs = performance.now() - input.startMs
  if ((input.cli.json || input.cli.format === "json") && !input.cli.agent) {
    writeReceiptFile(input.cli.receipt, receipt)
    const jsonPayload = { ...receipt, scan: input.coverage, mode, detectedFrameworks, scannedFiles: input.fileCount, durationMs: Math.round(durationMs) }
    process.stdout.write(`${JSON.stringify(jsonPayload, null, 2)}\n`)
    return exitCode
  }
  const format: OutputFormat = input.cli.json ? "json" : (input.cli.format ?? "pretty")
  const needFixKeys = input.cli.agent || format === "pretty"
  const fixableKeys = needFixKeys ? await computeFixableKeys(findings, agentScoped.baseDir, suppressFixHint, input.effectiveConfig) : undefined
  writeReceiptFile(input.cli.receipt, receipt)
  if (input.cli.agent) {
    process.stdout.write(
      await formatAgentReceiptOutput(receipt, exitCode, {
        cli: input.cli,
        baseDir: agentScoped.baseDir,
        mode,
        detectedFrameworks,
        suppressFixHint,
        ...(fixableKeys !== undefined ? { fixableKeys } : {}),
      })
    )
    return exitCode
  }
  process.stdout.write(
    await formatReceiptOutput(receipt, {
      format,
      quiet: input.cli.quiet,
      verbose: input.cli.verbose,
      durationMs,
      scannedFiles: input.fileCount,
      baseDir: agentScoped.baseDir,
      mode,
      detectedFrameworks,
      suppressFixHint,
      ...(fixableKeys !== undefined ? { fixableKeys } : {}),
    })
  )
  return exitCode
}
