// Packaged interpreters supply structured traces for the domains they own.
// A third-party analyzer must bind its findings and claims to engine results.
// This is a correctness boundary for plugins, not a sandbox for executable JS.
import { verifyEngineReceipt, type EngineKind, type EngineReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding } from "../receipt"
import type { Analysis, AnalysisReport } from "./analysis"

const packaged = new WeakSet<Analysis>()
export const compilerAnalysis = (analysis: Analysis): Analysis => {
  packaged.add(Object.freeze(analysis))
  return analysis
}
export const isCompilerAnalysis = (analysis: Analysis): boolean => packaged.has(analysis)

export const allowedEnginesForLevel = (level: ProofLevel): readonly EngineKind[] => {
  switch (level) {
    case "smt-proved":
      return ["bayleaf", "smt"]
    case "interval-proved":
      return ["interval"]
    case "model-checked":
    case "bounded-model-checked":
      return ["model-checker", "dfa", "smt", "bayleaf"]
    case "oracle-checked":
      return ["browser"]
    case "unverified":
    case "ast-pattern":
      return []
    default:
      return ["bayleaf", "smt", "interval", "model-checker", "dfa", "browser"]
  }
}

const validates = (receipt: EngineReceipt | undefined, ruleId: string, level: ProofLevel, violation: boolean, start: number): boolean => {
  const checked = verifyEngineReceipt(receipt, ruleId, allowedEnginesForLevel(level), start)
  if (!checked.ok) return false
  const { status, projection } = checked.meta
  const failed = status === "sat" || projection === "violated"
  return violation === failed
}

/** Only an invocation of the engine can supply a fresh receipt. Ids, titles,
 * rule prefixes, plugin names and serialized fields confer no authority. */
export const checkAnalysisEvidence = (report: AnalysisReport, selected: ReadonlySet<string>, start: number): AnalysisReport => {
  const trustBoundary = [...report.trustBoundary]
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const boundary = (id: string, reason: string) => {
    trustBoundary.push({ surface: id, reason, mitigation: "Attach the current solver result for this rule or use defineSourceRule to submit the property." })
  }
  for (const row of report.findings) {
    if (!selected.has(row.code)) continue
    const { receipt, ...plain } = row
    if (row.severity === "inconclusive" || !row.level || row.level === "unverified" || row.level === "ast-pattern") {
      findings.push({ ...plain, level: row.severity === "inconclusive" ? "unverified" : row.level })
    } else if (validates(receipt, row.code, row.level, true, start)) findings.push(row)
    else {
      boundary(row.code, "The plugin did not provide a matching refutation for this invocation.")
      findings.push({ ...plain, level: "unverified" })
    }
  }
  for (const claim of report.proved) {
    const id = claim.ruleId ?? claim.subject
    const receipts = [...(claim.receipt ? [claim.receipt] : []), ...(claim.receipts ?? [])]
    if (!selected.has(id)) {
      boundary(id, "The plugin supplied a claim with no selected owning rule.")
    } else if (receipts.length > 0 && receipts.every((token) => validates(token, id, claim.level, false, start))) {
      proved.push({ ...claim, ruleId: id })
    } else {
      const message = "The plugin supplied a proof without matching engine evidence from this invocation."
      boundary(id, message)
      findings.push({ code: id, location: claim.file ?? claim.subject, level: "unverified", severity: "inconclusive", message })
    }
  }
  return { findings, proved, trustBoundary, coveredRuleIds: new Set([...report.coveredRuleIds].filter((id) => selected.has(id))) }
}
