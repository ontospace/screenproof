import { verifyFocusGraph } from "../../check/focus/index"
import { extractProjectFocusGraphs } from "../focus"
import { emptyAnalysis, type AnalysisInput, type AnalysisReport } from "../../kernel/analysis"
import { sourceIndex } from "../../kernel/sources"
import { isTsxRel, loadTypeScript } from "../../verify/ast-utils"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"

export const FOCUS_RULE_ID = "core/focus-trap"
const PROPERTY = "Dialog focus entry, forward and reverse Tab containment, standard keyboard dismissal, and focus restoration"

export const runFocusAnalysis = async (opts: AnalysisInput): Promise<AnalysisReport> => {
  if (!opts.enabledRuleIds.has(FOCUS_RULE_ID)) return emptyAnalysis()
  const selectedFiles = new Set(opts.project.files.filter((file) => isTsxRel(file) && (opts.onlyFiles === undefined || opts.onlyFiles.has(file))))
  if (selectedFiles.size === 0) return emptyAnalysis()
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const report = { findings, proved, trustBoundary, coveredRuleIds }
  const ts = await loadTypeScript()
  if (ts === undefined) {
    findings.push({
      code: FOCUS_RULE_ID,
      severity: "inconclusive",
      level: "unverified",
      location: opts.project.rootDir,
      message: "TypeScript is required to lower dialog focus source.",
    })
    return report
  }
  const { codeFiles, missing } = sourceIndex(opts)
  for (const file of missing) {
    if (selectedFiles.has(file))
      findings.push({ code: FOCUS_RULE_ID, severity: "inconclusive", level: "unverified", location: file, message: "Dialog focus source is unavailable in the project snapshot." })
  }
  const graphs = await extractProjectFocusGraphs({ files: codeFiles, selectedFiles, ts, maxStates: opts.maxStates, timeoutMs: opts.timeoutMs, signal: opts.signal })
  if (graphs.length === 0 && findings.length === 0) return report
  coveredRuleIds.add(FOCUS_RULE_ID)
  trustBoundary.push({
    surface: FOCUS_RULE_ID,
    reason:
      "Source models cover settled modern React client commits, finite supplied props, document keyboard focus, and declared dialog controls. Stylesheet visibility, outside pointer hit testing, full browser chrome navigation, and native accessibility focus require platform evidence.",
    mitigation: "Check platform focus order and dismissal in a browser or native accessibility test.",
  })
  const rows = new Map<string, { site: (typeof graphs)[number]; reports: ReturnType<typeof verifyFocusGraph>[] }>()
  for (const extracted of graphs) {
    const row = rows.get(extracted.name) ?? { site: extracted, reports: [] }
    row.reports.push(verifyFocusGraph(extracted.graph))
    rows.set(extracted.name, row)
  }
  for (const { site, reports } of rows.values()) {
    const location = `${site.file}:${site.line}`
    const sent = new Set<string>()
    for (const report of reports) {
      for (const finding of report.findings) {
        const key = JSON.stringify([finding.code, finding.message, finding.trace])
        if (sent.has(key)) continue
        sent.add(key)
        findings.push({
          code: FOCUS_RULE_ID,
          severity: finding.severity,
          location,
          column: site.column,
          message: finding.message,
          level: finding.severity === "inconclusive" ? "unverified" : "model-checked",
          ...(finding.trace ? { counterexample: JSON.stringify(finding.trace) } : {}),
          meta: { focusFinding: finding.code, subject: site.name, graphDigest: report.evidence?.digest, checked: report.evidence?.checked },
        })
      }
    }
    const checked = reports.flatMap((report) => (report.evidence && report.evidence.modalChecks > 0 ? [report.evidence] : []))
    if (checked.length > 0 && reports.every((report) => report.ok))
      proved.push({
        ruleId: FOCUS_RULE_ID,
        subject: site.name,
        file: site.file,
        line: site.line,
        property: PROPERTY,
        level: "model-checked",
        detail: checked
          .map(({ checked, states, transitions, digest }) => `${checked} obligations across ${states} reached states and ${transitions} transitions (${digest}).`)
          .join(" "),
      })
  }
  return report
}
