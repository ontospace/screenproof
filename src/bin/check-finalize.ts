// lemmascript-exempt(io-adapter): Receipt finalization, library/baseline filtering, autofix diffing, HTML report, and stdout emission for `screenproof check`.
import { writeHtmlReport, type CrawlReport, type GeometryReport, type LaunchedEngineKind } from "../browser/index"
import type { ScreenproofConfig } from "../kernel/types"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import { applyAutofixes, formatUnifiedAutofixDiff } from "../verify/autofix"
import { appendCheckMetadata, resolveProjectMode, suppressLibraryFindings } from "./check-config"
import { EXIT_USAGE, type ParsedCli } from "./cli-args"
import { emitReceipt } from "./commands"
import { applyBaseline, matchesRulePatterns, writeBaselineFile } from "./commands-doctor"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { listDetectedFrameworks, type ProjectFeatures } from "./fs-scan"

type LoadedCfg = Parameters<typeof appendCheckMetadata>[6]

export interface FinalizeCheckInput {
  readonly cli: ParsedCli
  readonly target: string
  readonly rootDir: string
  readonly fileCount: number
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
  readonly callerAborted: boolean
  readonly startMs: number
}

const pushSuppressionNote = (trust: TrustBoundaryItem[], surface: string, suppressed: number, reason: string, mitigation: string): void => {
  if (suppressed > 0) trust.push({ surface, reason, mitigation })
}

const writeAutofixOutput = (cli: ParsedCli, findings: readonly ReceiptFinding[], rootDir: string): void => {
  if (!cli.fix) return
  const fixRes = applyAutofixes(findings, { baseDir: rootDir, dryRun: cli.dryRun })
  process.stderr.write(`Auto-fix (${cli.dryRun ? "dry-run" : "applied"}): ${fixRes.appliedCount} edit(s) across ${fixRes.fixedFiles.length} file(s).\n`)
  if (cli.diff) {
    ;(cli.json || cli.agent ? process.stderr : process.stdout).write(formatUnifiedAutofixDiff(fixRes.diffs))
    return
  }
  for (const d of fixRes.diffs) process.stderr.write(`  ${d.file}:${d.line} [${d.code}]\n    - ${d.before.trim()}\n    + ${d.after.trim()}\n`)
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

const applyFilters = (input: FinalizeCheckInput, mode: "app" | "library", trust: TrustBoundaryItem[]): ReceiptFinding[] => {
  const libFiltered = suppressLibraryFindings(input.findings, mode, input.rootDir)
  pushSuppressionNote(
    trust,
    "Library mode",
    libFiltered.suppressed,
    `Suppressed ${libFiltered.suppressed} app-entry-only finding(s).`,
    "Run without --library to enforce app-entry checks."
  )
  let findings: ReceiptFinding[] = libFiltered.kept
  if (input.cli.rules.length > 0) findings = findings.filter((f) => matchesRulePatterns(f.code, input.cli.rules))
  if (input.cli.updateBaseline !== undefined) {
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
  return findings
}

/** Finalize filters, metadata, autofix output, receipt emission, and exit code for `screenproof check`. */
export const finalizeCheckRun = (input: FinalizeCheckInput): number => {
  const mode = resolveProjectMode(input.cli, input.effectiveConfig, input.features)
  const detectedFrameworks = listDetectedFrameworks(input.features)
  const trustBoundary: TrustBoundaryItem[] = [...input.trustBoundary, ...warningTrustItems(input.discoveredWarnings)]
  const findings = applyFilters(input, mode, trustBoundary)
  appendCheckMetadata(
    input.cli,
    input.target,
    input.rootDir,
    input.fileCount,
    input.capHit,
    input.didTimeout,
    input.loaded,
    input.onlyFiles,
    input.scopeLabel,
    findings,
    trustBoundary
  )
  writeAutofixOutput(input.cli, findings, input.rootDir)
  const receipt = createReceipt({ target: input.target, proved: input.proved, trustBoundary, findings })
  const warnings = findings.filter((f) => f.severity === "warning").length
  const exitCode = input.crawlMissingChromium
    ? EXIT_USAGE
    : exitCodeForReceipt(receipt.passed, input.runnerInconclusive || receipt.inconclusive, isStrict(input.cli), input.callerAborted, warnings, input.cli.maxWarnings)
  maybeWriteHtml(input.cli, input.target, input.crawlUrl, input.crawlHtml, findings, input.proved)
  emitReceipt(input.cli, receipt, exitCode, { durationMs: performance.now() - input.startMs, baseDir: input.rootDir, mode, detectedFrameworks })
  return exitCode
}
