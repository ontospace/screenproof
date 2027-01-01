// Receipt finalization, library/baseline filtering, autofix diffing, HTML report, and stdout emission for `screenproof check`.
import { existsSync, readFileSync } from "node:fs"
import { isAbsolute, join, relative, resolve } from "node:path"
import { writeHtmlReport, type CrawlReport, type GeometryReport, type LaunchedEngineKind } from "../browser/index"
import type { ScreenproofConfig } from "../kernel/types"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import { applyAutofixes, formatUnifiedAutofixDiff, isAutofixableRule } from "../verify/autofix"
import { formatAgentReceiptOutput } from "./agent-output"
import { appendCheckMetadata, resolveProjectMode, suppressLibraryFindings } from "./check-config"
import { EXIT_USAGE, type ParsedCli } from "./cli-args"
import { writeReceiptFile } from "./commands"
import { applyBaseline, matchesRulePatterns, writeBaselineFile } from "./commands-doctor"
import { exitCodeForReceipt, isStrict } from "./commands-extra"
import { isValidHttpUrl } from "./crawl-probe"
import { formatReceiptOutput, parseFindingLocation, type OutputFormat } from "./format"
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

const writeAutofixOutput = (cli: ParsedCli, findings: readonly ReceiptFinding[], rootDir: string): number | undefined => {
  if (!cli.fix) return undefined
  const fixRes = applyAutofixes(findings, { baseDir: rootDir, dryRun: cli.dryRun })
  process.stderr.write(`Auto-fix (${cli.dryRun ? "dry-run" : "applied"}): ${fixRes.appliedCount} edit(s) across ${fixRes.fixedFiles.length} file(s).\n`)
  if (cli.diff) {
    ;(cli.json || cli.agent ? process.stderr : process.stdout).write(formatUnifiedAutofixDiff(fixRes.diffs))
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

const ASYNC_RACE_SETTER_RE = /^Setter "([^"]+)" after /

const coalesceAsyncUnmountRaces = (items: readonly ReceiptFinding[]): ReceiptFinding[] => {
  const seen = new Set<string>()
  const out: ReceiptFinding[] = []
  for (const f of items) {
    if (f.code !== "react/async-unmount-race") {
      out.push(f)
      continue
    }
    const setter = ASYNC_RACE_SETTER_RE.exec(f.message)?.[1]
    if (setter === undefined) {
      out.push(f)
      continue
    }
    const loc = parseFindingLocation(f.location)
    const key = `${loc.file}\0${setter}\0${loc.line ?? 0}`
    if (seen.has(key)) continue
    seen.add(key)
    out.push(f)
  }
  return out
}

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
  let findings: ReceiptFinding[] = coalesceAsyncUnmountRaces(libFiltered.kept)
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

const KNOWN_FRAMEWORK_PREFIXES: readonly string[] = ["react", "expo", "vue", "svelte", "solid", "angular", "nextjs", "http", "db", "prisma", "effect", "exact"]

const collectActiveFrameworks = (base: readonly string[], findings: readonly ReceiptFinding[]): readonly string[] => {
  const seen = new Set<string>(base)
  for (const f of findings) {
    for (const fw of KNOWN_FRAMEWORK_PREFIXES) {
      if (f.code.startsWith(`${fw}/`)) seen.add(fw)
    }
  }
  return [...seen].sort((a, b) => a.localeCompare(b))
}

const dedupeExactFindings = (items: readonly ReceiptFinding[]): ReceiptFinding[] => {
  const seen = new Set<string>()
  const out: ReceiptFinding[] = []
  for (const f of items) {
    const key = `${f.code}\0${f.location}\0${f.message}`
    if (seen.has(key)) continue
    seen.add(key)
    out.push(f)
  }
  return out
}

const AUTO_FOCUS_MODAL_LIB_RE =
  /from\s+["'](?:@material-ui\/core(?:\/(?:Modal|Dialog))?|@mui\/material(?:\/(?:Modal|Dialog))?|@radix-ui\/react-dialog|radix-ui|@headlessui\/react|@ariakit\/react|vaul)["']/
const EXPO_DUP_ROOT_RE = /^Route "expo-router:[^"]+" \(\/\) duplicates earlier route "expo-router:[^"]+" \(\/\)\.$/
const PROXY_FETCH_RE = /\bfetch\s*\([^)]*(?:\.toString\(\)|\btarget\b|\bupstream\b)/

const readTextCached = (cache: Map<string, string | null>, rootDir: string, relFile: string): string | null => {
  if (isValidHttpUrl(relFile)) return null
  if (cache.has(relFile)) return cache.get(relFile) ?? null
  const abs = resolve(rootDir, relFile)
  if (!existsSync(abs)) {
    cache.set(relFile, null)
    return null
  }
  try {
    const text = readFileSync(abs, "utf8")
    cache.set(relFile, text)
    return text
  } catch {
    cache.set(relFile, null)
    return null
  }
}

const hasExpoAuthGroupGating = (rootDir: string): boolean => {
  for (const base of ["src/app", "app"]) {
    const appDir = join(rootDir, base)
    if (!existsSync(appDir)) continue
    const hasAuthGroups = ["(auth)", "(public)"].some((g) => ["_layout.tsx", "_layout.ts", "_layout.jsx", "_layout.js"].some((f) => existsSync(join(appDir, g, f))))
    if (hasAuthGroups) return true
    for (const f of ["index.tsx", "index.ts", "index.jsx", "index.js"]) {
      const idx = join(appDir, f)
      if (!existsSync(idx)) continue
      try {
        if (/\bRedirect\b|\brouter\.replace\b/.test(readFileSync(idx, "utf8"))) return true
      } catch {
        continue
      }
    }
  }
  return false
}

const suppressRuntimeFalsePositives = (items: readonly ReceiptFinding[], rootDir: string): ReceiptFinding[] => {
  const fileCache = new Map<string, string | null>()
  const expoGated = items.some((f) => f.code === "core/routing" && EXPO_DUP_ROOT_RE.test(f.message)) ? hasExpoAuthGroupGating(rootDir) : false
  return items.filter((f) => {
    if (f.code === "core/focus-trap" && f.message.includes("does not declare a returnTarget")) {
      const text = readTextCached(fileCache, rootDir, parseFindingLocation(f.location).file)
      if (text !== null && AUTO_FOCUS_MODAL_LIB_RE.test(text) && !/\bdisableRestoreFocus(?:\s*=\s*\{?\s*true\s*\}?|\b(?!\s*=\s*\{\s*false\s*\}))/.test(text)) return false
    }
    if (expoGated && f.code === "core/routing" && EXPO_DUP_ROOT_RE.test(f.message)) return false
    if (f.code === "core/streaming-crash-free") {
      const text = readTextCached(fileCache, rootDir, parseFindingLocation(f.location).file)
      if (text !== null && PROXY_FETCH_RE.test(text) && !/EventSource|text\/event-stream/.test(text) && /\b(?:redirect\s*:\s*["']manual["']|proxy|upstream)\b/i.test(text))
        return false
    }
    return true
  })
}

const computeFixableKeys = (findings: readonly ReceiptFinding[], baseDir: string, suppressFixHint: boolean): ReadonlySet<string> => {
  const keys = new Set<string>()
  if (suppressFixHint) return keys
  for (const f of findings) {
    if (!isAutofixableRule(f.code)) continue
    if (applyAutofixes([f], { baseDir, dryRun: true }).appliedCount > 0) keys.add(`${f.code}\0${f.location}`)
  }
  return keys
}

const stripInconclusiveProofLevel = (items: readonly ReceiptFinding[]): ReceiptFinding[] =>
  items.map((f) => {
    if (f.severity !== "inconclusive" || f.level !== "static-ir-proved") return f
    const copy: { -readonly [K in keyof ReceiptFinding]: ReceiptFinding[K] } = { ...f }
    delete copy.level
    return copy
  })

/** Finalize filters, metadata, autofix output, receipt emission, and exit code for `screenproof check`. */
export const finalizeCheckRun = (input: FinalizeCheckInput): number => {
  const mode = resolveProjectMode(input.cli, input.effectiveConfig, input.features)
  const trustBoundary: TrustBoundaryItem[] = [...input.trustBoundary, ...warningTrustItems(input.discoveredWarnings)]
  const filteredFindings = applyFilters(input, mode, trustBoundary)
  const agentScoped = input.cli.agent ? prefixAgentLocations(filteredFindings, input.rootDir) : { findings: filteredFindings, baseDir: input.rootDir }
  const findings = dedupeExactFindings(suppressRuntimeFalsePositives(stripInconclusiveProofLevel(agentScoped.findings), agentScoped.baseDir))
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
  const appliedFixCount = writeAutofixOutput(input.cli, findings, agentScoped.baseDir)
  const suppressFixHint = appliedFixCount === 0
  const receipt = createReceipt({ target: input.target, proved: input.proved, trustBoundary, findings })
  const warnings = findings.filter((f) => f.severity === "warning").length
  const exitCode = input.crawlMissingChromium
    ? EXIT_USAGE
    : exitCodeForReceipt(receipt.passed, input.runnerInconclusive || receipt.inconclusive, isStrict(input.cli), input.callerAborted, warnings, input.cli.maxWarnings)
  maybeWriteHtml(input.cli, input.target, input.crawlUrl, input.crawlHtml, findings, input.proved)
  const durationMs = performance.now() - input.startMs
  if ((input.cli.json || input.cli.format === "json") && !input.cli.agent) {
    writeReceiptFile(input.cli.receipt, receipt)
    const jsonPayload = { ...receipt, mode, detectedFrameworks, scannedFiles: input.fileCount, durationMs: Math.round(durationMs) }
    process.stdout.write(`${JSON.stringify(jsonPayload, null, 2)}\n`)
    return exitCode
  }
  const format: OutputFormat = input.cli.json ? "json" : (input.cli.format ?? "pretty")
  const needFixKeys = input.cli.agent || format === "pretty"
  const fixableKeys = needFixKeys ? computeFixableKeys(findings, agentScoped.baseDir, suppressFixHint) : undefined
  writeReceiptFile(input.cli.receipt, receipt)
  if (input.cli.agent) {
    process.stdout.write(
      formatAgentReceiptOutput(receipt, exitCode, {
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
    formatReceiptOutput(receipt, {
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
