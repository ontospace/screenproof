// Enriched structured JSON formatter for coding agents (`--agent`) with remediation, code frames, rule summary, and next commands.
import { existsSync, readFileSync } from "node:fs"
import { isAbsolute, relative, resolve } from "node:path"
import type { ReceiptFinding, VerificationReceipt } from "../receipt"
import { isAutofixableRule } from "../verify/autofix"
import { findRuleById } from "./catalog"
import { EXIT_INCONCLUSIVE, EXIT_OK } from "./cli-args"
import { isValidHttpUrl } from "./crawl-probe"
import { parseFindingLocation } from "./format"

const AGENT_FINDINGS_LIMIT = 20
const MAX_NEXT_FILES = 3

export interface AgentFormatMeta {
  readonly baseDir?: string
  readonly mode?: "app" | "library"
  readonly detectedFrameworks?: readonly string[]
  readonly fixableKeys?: ReadonlySet<string>
  readonly suppressFixHint?: boolean
}

const isFindingFixable = (finding: ReceiptFinding, meta: AgentFormatMeta): boolean => {
  if (meta.suppressFixHint === true) return false
  if (meta.fixableKeys !== undefined) return meta.fixableKeys.has(`${finding.code}\0${finding.location}`)
  return isAutofixableRule(finding.code)
}

const agentStatus = (receipt: VerificationReceipt, exitCode: number): string => {
  if (exitCode === EXIT_OK) return receipt.inconclusive ? "inconclusive-warn" : "pass"
  return exitCode === EXIT_INCONCLUSIVE ? "inconclusive" : "fail"
}

const isInsideBase = (baseAbs: string, absPath: string): boolean => {
  const rel = relative(baseAbs, absPath)
  return !rel.startsWith("..") && !isAbsolute(rel)
}

const resolveReadablePath = (baseDir: string, file: string): string | undefined => {
  if (isValidHttpUrl(file)) return undefined
  const baseAbs = resolve(baseDir)
  const abs = resolve(baseAbs, file)
  return isInsideBase(baseAbs, abs) && existsSync(abs) ? abs : undefined
}

const readFileLinesSafe = (abs: string): readonly string[] | null => {
  try {
    return readFileSync(abs, "utf8").split(/\r?\n/)
  } catch {
    return null
  }
}

const readSafeFileLines = (baseDir: string, file: string, cache: Map<string, readonly string[] | null>): readonly string[] | null => {
  if (cache.has(file)) return cache.get(file) ?? null
  const abs = resolveReadablePath(baseDir, file)
  const lines = abs !== undefined ? readFileLinesSafe(abs) : null
  cache.set(file, lines)
  return lines
}

const sliceCodeFrame = (lines: readonly string[], line: number): string => {
  const start = Math.max(1, line - 1)
  const end = Math.min(lines.length, line + 1)
  const out: string[] = []
  for (let ln = start; ln <= end; ln += 1) {
    const marker = ln === line ? ">" : " "
    out.push(`${marker} ${ln} | ${lines[ln - 1] ?? ""}`)
  }
  return out.join("\n")
}

const buildCodeFrame = (baseDir: string, location: string, cache: Map<string, readonly string[] | null>): string | undefined => {
  const loc = parseFindingLocation(location)
  if (loc.line === undefined) return undefined
  const lines = readSafeFileLines(baseDir, loc.file, cache)
  if (lines === null || loc.line > lines.length) return undefined
  return sliceCodeFrame(lines, loc.line)
}

const nonEmptyText = (value: string | undefined): string | undefined => {
  const trimmed = value?.trim()
  return trimmed !== undefined && trimmed.length > 0 ? trimmed : undefined
}

const resolveRemediation = (finding: ReceiptFinding): string | undefined => nonEmptyText(finding.remediation) ?? nonEmptyText(findRuleById(finding.code)?.remediation)

const enrichAgentFinding = (finding: ReceiptFinding, baseDir: string, cache: Map<string, readonly string[] | null>, meta: AgentFormatMeta) => {
  const remediation = resolveRemediation(finding)
  const codeFrame = buildCodeFrame(baseDir, finding.location, cache)
  return {
    ...finding,
    fixable: isFindingFixable(finding, meta),
    ...(remediation !== undefined ? { remediation } : {}),
    ...(codeFrame !== undefined ? { codeFrame } : {}),
  }
}

const buildSummaryByRule = (findings: readonly ReceiptFinding[]): Record<string, number> => {
  const summary: Record<string, number> = {}
  for (const f of findings) {
    summary[f.code] = (summary[f.code] ?? 0) + 1
  }
  return summary
}

const collectUniqueFiles = (findings: readonly ReceiptFinding[]): string[] => {
  const local = findings.map((f) => parseFindingLocation(f.location).file).filter((file) => !isValidHttpUrl(file))
  return [...new Set(local)].slice(0, MAX_NEXT_FILES)
}

const buildNextCommands = (findings: readonly ReceiptFinding[], target: string, meta: AgentFormatMeta): string[] => {
  if (findings.length === 0) return []
  const cmds: string[] = []
  if (meta.suppressFixHint !== true && findings.some((f) => isFindingFixable(f, meta))) {
    cmds.push(`screenproof check ${target} --fix --dry-run --diff`)
    cmds.push(`screenproof check ${target} --fix`)
  }
  for (const file of collectUniqueFiles(findings)) {
    cmds.push(`screenproof check ${file} --agent`)
  }
  return cmds
}

const optionalAgentMeta = (receipt: VerificationReceipt, meta: AgentFormatMeta) => ({
  ...(receipt.engine !== undefined ? { engine: receipt.engine } : {}),
  ...(meta.mode !== undefined ? { mode: meta.mode } : {}),
})

/** Format enriched structured JSON output designed for coding agents (`--agent`). */
export const formatAgentReceiptOutput = (receipt: VerificationReceipt, exitCode: number, meta: AgentFormatMeta = {}): string => {
  const baseDir = meta.baseDir ?? process.cwd()
  const cache = new Map<string, readonly string[] | null>()
  const shown = receipt.findings.slice(0, AGENT_FINDINGS_LIMIT).map((f) => enrichAgentFinding(f, baseDir, cache, meta))
  const payload = {
    schemaVersion: receipt.schemaVersion,
    status: agentStatus(receipt, exitCode),
    exitCode,
    target: receipt.target,
    digest: receipt.digest,
    ...optionalAgentMeta(receipt, meta),
    detectedFrameworks: meta.detectedFrameworks ?? [],
    provedCount: receipt.proved.length,
    findingCount: receipt.findings.length,
    truncatedCount: Math.max(0, receipt.findings.length - shown.length),
    summaryByRule: buildSummaryByRule(receipt.findings),
    trustBoundaryCount: receipt.trustBoundary.length,
    findings: shown,
    replayTokens: receipt.findings.flatMap((f) => (f.replayToken !== undefined ? [f.replayToken] : [])),
    nextCommands: buildNextCommands(receipt.findings, receipt.target, meta),
  }
  return `${JSON.stringify(payload)}\n`
}
