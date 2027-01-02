// Multi-format CLI output renderer (pretty with code frames & ANSI gating, compact, json, sarif, github).
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import { formatProofBounds, type ReceiptClaim, type ReceiptFinding, type VerificationReceipt } from "../receipt"
import { plannedKeys } from "./fix-hints"
import { autofixFindingKey } from "../verify/autofix"
import { findRuleById } from "./catalog"
import { isValidHttpUrl, parseFindingLocation, type ParsedLocation } from "../kernel/severity"
export { parseFindingLocation, type ParsedLocation }
import { formatSarifReceipt } from "./format-sarif"

const MAX_CARET_LEN = 60
const MAX_TRACE_LINES = 5

export type OutputFormat = "pretty" | "compact" | "json" | "sarif" | "github"

export interface FormatOptions {
  readonly format: OutputFormat
  readonly durationMs?: number
  readonly verbose?: boolean
  readonly quiet?: boolean
  readonly color?: boolean
  readonly baseDir?: string
  readonly mode?: "app" | "library"
  readonly detectedFrameworks?: readonly string[]
  readonly scannedFiles?: number
  readonly fixableKeys?: ReadonlySet<string>
  readonly suppressFixHint?: boolean
}

interface Palette {
  readonly enabled: boolean
  readonly bold: (s: string) => string
  readonly dim: (s: string) => string
  readonly red: (s: string) => string
  readonly yellow: (s: string) => string
  readonly cyan: (s: string) => string
  readonly green: (s: string) => string
  readonly magenta: (s: string) => string
}

/** Determine whether ANSI color output should be enabled, respecting `NO_COLOR`, `FORCE_COLOR`, and TTY status. */
export const shouldUseColor = (explicit?: boolean): boolean => {
  if (explicit !== undefined) return explicit
  if (process.env.NO_COLOR !== undefined) return false
  const force = process.env.FORCE_COLOR
  if (force !== undefined) return force !== "0" && force.toLowerCase() !== "false"
  return process.stdout.isTTY === true
}

const makePalette = (enabled: boolean): Palette => {
  const wrap = (code: string, s: string): string => (enabled ? `\x1b[${code}m${s}\x1b[0m` : s)
  return {
    enabled,
    bold: (s) => wrap("1", s),
    dim: (s) => wrap("2", s),
    red: (s) => wrap("31", s),
    yellow: (s) => wrap("33", s),
    cyan: (s) => wrap("36", s),
    green: (s) => wrap("32", s),
    magenta: (s) => wrap("35", s),
  }
}

const readSourceLines = (cache: Map<string, readonly string[] | null>, baseDir: string, file: string): readonly string[] | null => {
  if (isValidHttpUrl(file)) return null
  if (cache.has(file)) return cache.get(file) ?? null
  const abs = resolve(baseDir, file)
  if (!existsSync(abs)) {
    cache.set(file, null)
    return null
  }
  try {
    const lines = readFileSync(abs, "utf8").split(/\r?\n/)
    cache.set(file, lines)
    return lines
  } catch {
    cache.set(file, null)
    return null
  }
}

const renderCodeFrame = (lines: readonly string[], finding: ReceiptFinding, line: number, col: number | undefined, p: Palette): string[] => {
  if (line < 1 || line > lines.length) return []
  const start = Math.max(1, line - 1)
  const end = Math.min(lines.length, line + 1)
  const gutterWidth = String(end).length
  const out: string[] = []
  for (let ln = start; ln <= end; ln += 1) {
    const text = (lines[ln - 1] ?? "").replace(/\t/g, "  ")
    const numStr = String(ln).padStart(gutterWidth, " ")
    const marker = ln === line ? (finding.severity === "error" ? p.red(">") : p.yellow(">")) : " "
    out.push(`  ${marker} ${p.dim(`${numStr} │`)} ${ln === line ? text : p.dim(text)}`)
    if (ln === line) {
      const startCol = Math.max(1, col ?? Math.max(1, text.search(/\S/) + 1))
      const rawLen = finding.endColumn !== undefined && finding.endColumn > startCol ? finding.endColumn - startCol : Math.max(1, text.trimEnd().length - startCol + 1)
      const caretLen = Math.min(Math.max(1, rawLen), MAX_CARET_LEN)
      const pad = " ".repeat(Math.max(0, startCol - 1))
      const carets = `^${"~".repeat(Math.max(0, caretLen - 1))}`
      const coloredCarets = finding.severity === "error" ? p.red(carets) : p.yellow(carets)
      out.push(`    ${" ".repeat(gutterWidth)} ${p.dim("│")} ${pad}${coloredCarets}`)
    }
  }
  return out
}

const renderTraceBox = (finding: ReceiptFinding, p: Palette): string[] => {
  const rows: string[] = []
  if (finding.counterexample !== undefined) {
    const first = finding.counterexample.trim().split(/\r?\n/)
    rows.push(`counterexample: ${first[0] ?? ""}`)
    for (const extra of first.slice(1, MAX_TRACE_LINES)) rows.push(`  ${extra}`)
    if (first.length > MAX_TRACE_LINES) rows.push(`  ... (${first.length - MAX_TRACE_LINES} more line(s))`)
  }
  if (finding.replayToken !== undefined) {
    rows.push(`replay: screenproof replay ${finding.replayToken}`)
  }
  if (rows.length === 0) return []
  return [`    ${p.dim("┌─ trace")}`, ...rows.map((r) => `    ${p.dim("│")} ${p.magenta(r)}`), `    ${p.dim("└─")}`]
}

const formatHelpHint = (finding: ReceiptFinding): string | undefined => {
  if (finding.remediation !== undefined && finding.remediation.trim().length > 0) return finding.remediation.trim()
  const entry = findRuleById(finding.code)
  if (entry === undefined) return undefined
  const firstLine = entry.remediation.split(/\r?\n/)[0]?.trim()
  return firstLine !== undefined && firstLine.length > 0 ? firstLine : undefined
}

const severityBadge = (sev: ReceiptFinding["severity"], p: Palette): string => {
  if (sev === "error") return p.red(p.bold("error"))
  if (sev === "warning") return p.yellow(p.bold("warn"))
  return p.cyan(p.bold("inconclusive"))
}

const collapseSingleLine = (text: string): string => text.replace(/\s+/g, " ").trim()
/** Strip trailing redundant `Counterexample: ...` or `(counterexample: ...)` text when `counterexample` is displayed separately. */
export const stripRedundantCounterexample = (message: string, counterexample: string | undefined): string => {
  if (counterexample === undefined || counterexample.trim().length === 0) return message
  const stripped = message
    .replace(/\s+Counterexample:\s*[\s\S]*$/i, "")
    .replace(/\s*\(counterexample:\s*[\s\S]*?\)\s*$/i, "")
    .trimEnd()
  return stripped.length > 0 ? stripped : message
}
const escapeGithubData = (text: string): string => collapseSingleLine(text).replace(/%/g, "%25").replace(/\r/g, "%0D").replace(/\n/g, "%0A")
const escapeGithubProp = (text: string): string => escapeGithubData(text).replace(/:/g, "%3A").replace(/,/g, "%2C")

const proofLabel = (item: ReceiptClaim): string => {
  const bounds = formatProofBounds(item)
  return bounds ? `[${item.level}, ${bounds}]` : `[${item.level}]`
}

// Keep the scope visible in the default report without having to open the full receipt.
const scopeSummary = (receipt: VerificationReceipt) => {
  const groups = new Map<string, number>()
  for (const claim of receipt.proved) {
    const scope = formatProofBounds(claim) || (claim.level === "bounded-model-checked" ? claim.detail : "")
    if (scope) groups.set(scope, (groups.get(scope) ?? 0) + 1)
  }
  return [...groups].map(([scope, count]) => `${count} proved within ${scope}`)
}

/** Format findings as one-line-per-finding `compact` output. */
export const formatCompactReceipt = (findings: readonly ReceiptFinding[], receipt: VerificationReceipt): string => {
  if (findings.length === 0) {
    return [`${receipt.target}: 0 findings (${receipt.proved.length} proved)`, ...scopeSummary(receipt), ""].join("\n")
  }
  const lines = findings.map((f) => {
    const loc = parseFindingLocation(f.location)
    const col = f.column ?? loc.col ?? 1
    const line = loc.line ?? 1
    return `${loc.file}:${line}:${col}: ${f.severity} [${f.code}] ${collapseSingleLine(f.message)}`
  })
  return [...lines, ...scopeSummary(receipt), ""].join("\n")
}

/** Format findings as GitHub Actions workflow annotations. */
export const formatGithubReceipt = (findings: readonly ReceiptFinding[]): string => {
  const lines = findings.map((f) => {
    const loc = parseFindingLocation(f.location)
    const level = f.severity === "error" ? "error" : f.severity === "warning" ? "warning" : "notice"
    const props = [`file=${escapeGithubProp(loc.file)}`]
    if (loc.line !== undefined) props.push(`line=${loc.line}`)
    const col = f.column ?? loc.col
    if (col !== undefined) props.push(`col=${col}`)
    if (f.endLine !== undefined) props.push(`endLine=${f.endLine}`)
    if (f.endColumn !== undefined) props.push(`endColumn=${f.endColumn}`)
    props.push(`title=${escapeGithubProp(f.code)}`)
    const message = loc.entity !== undefined ? `[${loc.entity}] ${f.message}` : f.message
    return `::${level} ${props.join(",")}::${escapeGithubData(message)}`
  })
  return lines.length > 0 ? `${lines.join("\n")}\n` : ""
}

const formatFrameworkLabel = (fws: readonly string[] | undefined): string =>
  fws !== undefined && fws.length > 0 ? `frameworks: ${[...fws].sort((a, b) => a.localeCompare(b)).join(", ")}` : ""

const formatPrettyHeader = (opts: Omit<FormatOptions, "format">, p: Palette): string | undefined => {
  const parts = [formatFrameworkLabel(opts.detectedFrameworks), opts.mode === "library" ? "mode: library" : ""].filter(Boolean)
  return parts.length > 0 ? p.dim(`screenproof (${parts.join(" | ")})`) : undefined
}

const formatFixHintLine = async (findings: readonly ReceiptFinding[], opts: Omit<FormatOptions, "format">, p: Palette): Promise<string | undefined> => {
  if (opts.suppressFixHint === true) return undefined
  const keys = opts.fixableKeys ?? (await plannedKeys(findings, opts.baseDir))
  const fixable = findings.filter((f) => keys.has(autofixFindingKey(f)))
  if (fixable.length === 0) return undefined
  const ruleCount = new Set(fixable.map((f) => f.code)).size
  return p.green(`${fixable.length} finding(s) in ${ruleCount} fixable rule(s). Run with --fix --dry-run to preview edits.`)
}

/** Format a `VerificationReceipt` as rich terminal `pretty` output with code frames and trace boxes. */
export const formatPrettyReceipt = async (receipt: VerificationReceipt, findings: readonly ReceiptFinding[], opts: Omit<FormatOptions, "format">): Promise<string> => {
  const p = makePalette(shouldUseColor(opts.color))
  const baseDir = opts.baseDir ?? process.cwd()
  const fileCache = new Map<string, readonly string[] | null>()
  const out: string[] = []
  const header = formatPrettyHeader(opts, p)
  if (header !== undefined && !opts.quiet) out.push(header)

  const violations = findings.filter((f) => f.severity !== "inconclusive")
  const unresolved = findings.filter((f) => f.severity === "inconclusive")
  for (const batch of [violations, unresolved]) {
    if (!batch.length) continue
    if (unresolved.length) out.push(p.bold(batch === violations ? "Violations (" + batch.length + ")" : "Inconclusive (" + batch.length + ")"))
    const groups = new Map<string, Array<{ readonly finding: ReceiptFinding; readonly loc: ParsedLocation }>>()

    for (const finding of batch) {
      const loc = parseFindingLocation(finding.location)
      const bucket = groups.get(loc.file) ?? []
      bucket.push({ finding, loc })
      groups.set(loc.file, bucket)
    }

    const sortedFiles = [...groups.keys()].sort((a, b) => a.localeCompare(b))
    for (const file of sortedFiles) {
      const list = groups.get(file) ?? []
      list.sort((a, b) => {
        return (a.loc.line ?? 0) - (b.loc.line ?? 0) || (a.finding.column ?? a.loc.col ?? 0) - (b.finding.column ?? b.loc.col ?? 0) || a.finding.code.localeCompare(b.finding.code)
      })
      out.push(p.bold(file))
      const sourceLines = readSourceLines(fileCache, baseDir, file)
      for (const { finding: f, loc } of list) {
        const lineStr = loc.line !== undefined ? `:${loc.line}` : ""
        const colVal = f.column ?? loc.col
        const colStr = colVal !== undefined && loc.line !== undefined ? `:${colVal}` : ""
        const locTag = p.dim(`${lineStr}${colStr}`)
        const headline = collapseSingleLine(stripRedundantCounterexample(f.message, f.counterexample))
        out.push(`  ${severityBadge(f.severity, p)} ${p.cyan(`[${f.code}]`)}${locTag} ${headline}`)
        if (sourceLines !== null && loc.line !== undefined) {
          out.push(...renderCodeFrame(sourceLines, f, loc.line, colVal, p))
        }
        out.push(...renderTraceBox(f, p))
        const help = formatHelpHint(f)
        if (help !== undefined) {
          out.push(`    ${p.green("help:")} ${help}`)
        }
      }
      out.push("")
    }
  }
  if (!opts.quiet && receipt.proved.length > 0) {
    if (opts.verbose) {
      out.push(p.bold(`Proved (${receipt.proved.length} claim(s)):`))
      for (const item of receipt.proved) {
        out.push(`  ${p.green("✓")} ${p.dim(proofLabel(item))} ${item.subject}: ${item.property}`)
      }
      out.push("")
    } else {
      out.push(`${p.green("Proved:")} ${receipt.proved.length} claim(s) ${p.dim("(run with --verbose to list)")}`)
      for (const bound of scopeSummary(receipt)) out.push("  " + bound)
    }
  }

  let errors = 0
  let warnings = 0
  let inconclusive = 0
  for (const f of findings) {
    if (f.severity === "error") errors += 1
    else if (f.severity === "warning") warnings += 1
    else inconclusive += 1
  }
  const elapsed = ((opts.durationMs ?? 0) / 1000).toFixed(2)
  const fileCount = opts.scannedFiles ?? new Set(findings.map((f) => parseFindingLocation(f.location).file)).size
  const errText = errors > 0 ? p.red(`${errors} error(s)`) : `${errors} error(s)`
  const warnText = warnings > 0 ? p.yellow(`${warnings} warning(s)`) : `${warnings} warning(s)`
  const incText = inconclusive > 0 ? `, ${p.cyan(`${inconclusive} inconclusive`)}` : ""
  out.push(`${errText}, ${warnText}${incText}, ${receipt.proved.length} proved across ${fileCount} file(s) in ${elapsed}s`)
  const fixHint = await formatFixHintLine(findings, opts, p)
  if (fixHint !== undefined && !opts.quiet) out.push(fixHint)
  return `${out.join("\n")}\n`
}

/** Dispatch formatting across all 5 supported `--format` values, honoring `--quiet`. */
export const formatReceiptOutput = async (receipt: VerificationReceipt, opts: FormatOptions): Promise<string> => {
  const visibleFindings = opts.quiet ? receipt.findings.filter((f) => f.severity === "error") : receipt.findings
  switch (opts.format) {
    case "json":
      return `${JSON.stringify(receipt, null, 2)}\n`
    case "sarif":
      return formatSarifReceipt(receipt, visibleFindings)
    case "github":
      return formatGithubReceipt(visibleFindings)
    case "compact":
      return formatCompactReceipt(visibleFindings, receipt)
    case "pretty":
    default:
      return await formatPrettyReceipt(receipt, visibleFindings, opts)
  }
}
