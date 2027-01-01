import type { Node, SourceFile } from "../../lang/ts"
import type { ReceiptClaim, TrustBoundaryItem } from "../../receipt"
import type { AuditCode, AuditEvidence, AuditIssue, AuditLevel, AuditSite } from "./types"

export const relativeSourcePath = (file: SourceFile): string => (file.fileName.startsWith("/") ? file.fileName.slice(1) : file.fileName)

export const sourceLocation = (node: Node, source = node.getSourceFile()): Required<AuditSite> => {
  const { line, character } = source.getLineAndCharacterOfPosition(node.getStart(source))
  return { file: relativeSourcePath(source), line: line + 1, column: character + 1 }
}

export const assetLocator = (file: string, content: string): ((offset: number) => Required<AuditSite>) => {
  const lines = [0]
  for (let i = 0; i < content.length; i++) {
    const ch = content.charCodeAt(i)
    if (ch === 13 && content.charCodeAt(i + 1) === 10) continue
    if (ch === 10 || ch === 13) lines.push(i + 1)
  }
  return (offset) => {
    let lo = 0
    let hi = lines.length
    while (lo + 1 < hi) {
      const mid = Math.floor((lo + hi) / 2)
      if (lines[mid]! <= offset) lo = mid
      else hi = mid
    }
    return { file, line: lo + 1, column: offset - lines[lo]! + 1 }
  }
}

export const subjectAt = ({ file, line, column }: AuditSite): string => (line === undefined ? file : `${file}:${line}${column === undefined ? "" : `:${column}`}`)

export class AuditResults {
  readonly issues: AuditIssue[] = []
  private readonly issueKeys = new Set<string>()
  private readonly claims: ReceiptClaim[] = []
  private readonly covered = new Set<AuditCode>()
  private readonly boundaries: TrustBoundaryItem[] = []

  constructor(readonly enabled?: ReadonlySet<string>) {}

  has(code: AuditCode): boolean {
    return this.enabled === undefined || this.enabled.has(code)
  }

  issue(issue: AuditIssue): void {
    if (!this.has(issue.code)) return
    const key = JSON.stringify([issue.code, subjectAt(issue), issue.severity, issue.message])
    if (this.issueKeys.has(key)) return
    this.issueKeys.add(key)
    this.issues.push(issue)
    if (issue.level !== undefined && issue.level !== "unverified") this.covered.add(issue.code)
  }

  inconclusive(code: AuditCode, site: AuditSite, reason: string): void {
    this.issue({ ...site, code, severity: "inconclusive", level: "unverified", message: reason })
  }

  proved(code: AuditCode, site: AuditSite, property: string, level: Exclude<AuditLevel, "unverified">, detail: string): void {
    if (!this.has(code)) return
    const { file, line } = site
    this.claims.push({ ruleId: code, file, ...(line === undefined ? {} : { line }), subject: subjectAt(site), property, level, detail })
    this.covered.add(code)
  }

  boundary(item: TrustBoundaryItem): void {
    this.boundaries.push(item)
  }

  get ok(): boolean {
    return this.issues.every(({ severity }) => severity === "warning")
  }

  evidence(): AuditEvidence {
    const unknownRules = new Set(this.issues.filter(({ severity }) => severity === "inconclusive").map(({ code }) => code))
    return {
      proved: this.claims.filter(({ ruleId }) => ruleId !== undefined && !unknownRules.has(ruleId as AuditCode)),
      coveredRuleIds: [...this.covered].filter((code) => !unknownRules.has(code)),
      trustBoundary: this.boundaries,
    }
  }
}
