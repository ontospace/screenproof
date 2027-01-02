import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import type { Obligation } from "./float-model"

interface PartialReport {
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
}

interface OpenSite {
  readonly location: string
  readonly column: number
  readonly condition: string
  readonly arms: readonly ("then" | "else")[]
}

// Group a repeated missing-import premise only after every local proof,
// counterexample, and replay has been resolved. No success or unrelated
// failure participates in this grouping, even at the same source line.
export const groupImportIssues = (reports: readonly PartialReport[], sites: readonly (readonly [string, readonly Obligation[]])[]) => {
  const grouped = new Map<string, { first: PartialReport; sites: OpenSite[] }>()
  for (const [i, result] of reports.entries()) {
    if (!result || result.proved.length || result.findings.length !== 1 || result.trustBoundary.length !== 1) continue
    const issue = result.findings[0]!
    if (issue.severity !== "inconclusive" || issue.code !== "ts/unreachable-or-assertion-fail" || !issue.column) continue
    const paths = sites[i]![1]
    const guard = paths[0]
    if (!guard || !paths.every((p) => p.node === guard.node && p.branchGuard && p.state.unresolvedImports && p.unreachable === guard.unreachable)) continue
    const premise = result.trustBoundary[0]!
    const key = JSON.stringify([issue.code, premise.reason, premise.mitigation])
    const group = grouped.get(key) ?? { first: result, sites: [] }
    group.sites.push({
      location: issue.location,
      column: issue.column,
      condition: guard.node.getText(),
      // A missing statement covers both successors. The normal
      // reachability obligation at the guard concerns only its true edge.
      arms: guard.unreachable ? ["then"] : ["then", "else"],
    })
    grouped.set(key, group)
    if (group.first !== result) {
      result.findings.length = 0
      result.trustBoundary.length = 0
    }
  }
  for (const { first, sites: branchSites } of grouped.values()) {
    const issue = first.findings[0]!
    const boundary = first.trustBoundary[0]!
    const message = branchSites.length === 1 ? issue.message : boundary.reason + ". This affects " + branchSites.length + " guards. See meta.branchSites for each location and arm."
    first.findings[0] = { ...issue, message, meta: { ...issue.meta, branchSites } }
    first.trustBoundary[0] = { ...boundary, mitigation: "Provide the unresolved runtime modules and check each recorded control-flow edge." }
  }
}
