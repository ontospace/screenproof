import type { ReceiptClaim, TrustBoundaryItem } from "../../receipt"

export const ELEMENT_RULES = ["non-control-click", "dangerous-html", "javascript-url"] as const
export const ASSET_RULES = ["javascript-url", "leaked-secret", "inline-script", "missing-csp"] as const
export const SOURCE_RULES = [...ELEMENT_RULES, "branch-budget", "dead-component", "forbidden-import"] as const

export type ElementRule = (typeof ELEMENT_RULES)[number]
export type AuditCode = (typeof SOURCE_RULES)[number] | (typeof ASSET_RULES)[number]
export type AuditLevel = "static-ir-proved" | "smt-proved" | "model-checked" | "unverified"

export interface AuditIssue {
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: AuditCode
  readonly file: string
  readonly line?: number
  readonly column?: number
  readonly level?: AuditLevel
  readonly message: string
  readonly counterexample?: string
}

export interface AuditEvidence {
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: readonly AuditCode[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export interface BuiltAsset {
  readonly path: string
  readonly content: string
  readonly headers?: Readonly<Record<string, string>>
}

export interface BundleSecurityReport extends AuditEvidence {
  readonly ok: boolean
  readonly assetsScanned: number
  readonly issues: readonly AuditIssue[]
}

export interface AuditSite {
  readonly file: string
  readonly line?: number
  readonly column?: number
}
