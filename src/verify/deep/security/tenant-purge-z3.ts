// Z3 QF_LIA 2-tenant non-interference SMT encoding, evaluation, and receipt helpers for tenant-purge verifier.
import type tsModule from "typescript"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import type { SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import type { SmtRunOptions } from "../../smt"
import { runZ3Smt2 } from "../../smt"

type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

export interface TenantPurgeSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface TenantPurgeOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
}
export type TenantStateKind =
  | "zustand"
  | "redux"
  | "jotai"
  | "context"
  | "query-client"
  | "module-map"
  | "module-set"
  | "module-let"
  | "localStorage"
  | "sessionStorage"
  | "indexedDB"
  | "cache-api"
export interface TenantStateCell {
  readonly name: string
  readonly kind: TenantStateKind
  readonly storageKey?: string
  readonly location: string
  readonly keyedByTenant: boolean
  readonly written: boolean
  readonly clearedAllPaths: boolean
  readonly clearedPartialPaths: boolean
  readonly clearTargets: readonly string[]
}
export interface AsyncWriteSite {
  readonly location: string
  readonly source: "fetch" | "websocket" | "await"
  readonly targetName: string
  readonly guardedByAbortOrEpoch: boolean
  readonly keyedByTenant: boolean
}
export interface BoundaryFunctionInfo {
  readonly name: string
  readonly location: string
  readonly statements: readonly TsStatement[]
}
export interface TenantPurgeFinding {
  readonly code: "tenant-purge/uncleared-state" | "tenant-purge/partial-path-clear" | "tenant-purge/stale-async-write"
  readonly severity: "error"
  readonly location: string
  readonly message: string
  readonly stateName: string
  readonly witnessSteps: readonly string[]
  readonly level: ProofLevel
}
export interface TenantPurgeReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly stateCells: readonly TenantStateCell[]
  readonly boundaryFunctions: readonly string[]
  readonly asyncWrites: readonly AsyncWriteSite[]
  readonly findings: readonly TenantPurgeFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export const all = (...c: readonly boolean[]): boolean => c.every(Boolean)
export const any = (...c: readonly boolean[]): boolean => c.some(Boolean)

const buildCellNonInterferenceSmt = (cell: TenantStateCell): string => {
  const clearConstraint = cell.clearedAllPaths ? "(= path_clears 1)" : cell.clearedPartialPaths ? "(or (= path_clears 0) (= path_clears 1))" : "(= path_clears 0)"
  return [
    "(set-logic QF_LIA)",
    "(declare-const tenant_a_secret Int)",
    "(declare-const path_clears Int)",
    "(declare-const is_keyed Int)",
    "(declare-const state_after_switch Int)",
    "(declare-const tenant_b_obs Int)",
    "(assert (> tenant_a_secret 0))",
    `(assert (= is_keyed ${cell.keyedByTenant ? 1 : 0}))`,
    `(assert ${clearConstraint})`,
    "(assert (= state_after_switch (ite (= path_clears 1) 0 tenant_a_secret)))",
    "(assert (= tenant_b_obs (ite (= is_keyed 1) 0 state_after_switch)))",
    "(assert (> tenant_b_obs 0))",
    "(check-sat)",
  ].join("\n")
}
const buildAsyncInterferenceSmt = (site: AsyncWriteSite): string =>
  [
    "(set-logic QF_LIA)",
    "(declare-const tenant_a_payload Int)",
    "(declare-const epoch_start Int)",
    "(declare-const epoch_after_switch Int)",
    "(declare-const guard_enabled Int)",
    "(declare-const is_keyed Int)",
    "(declare-const commit_allowed Int)",
    "(declare-const tenant_b_obs Int)",
    "(assert (> tenant_a_payload 0))",
    "(assert (= epoch_start 1))",
    "(assert (= epoch_after_switch 2))",
    `(assert (= guard_enabled ${site.guardedByAbortOrEpoch ? 1 : 0}))`,
    `(assert (= is_keyed ${site.keyedByTenant ? 1 : 0}))`,
    "(assert (= commit_allowed (ite (or (= is_keyed 1) (and (= guard_enabled 1) (< epoch_start epoch_after_switch))) 0 1)))",
    "(assert (= tenant_b_obs (ite (= commit_allowed 1) tenant_a_payload 0)))",
    "(assert (> tenant_b_obs 0))",
    "(check-sat)",
  ].join("\n")
export { buildSecurityZ3Opts } from "./z3-opts"
const cellFinding = (cell: TenantStateCell, boundaryLabel: string, level: ProofLevel): TenantPurgeFinding => {
  const partial = cell.clearedPartialPaths
  return {
    code: partial ? "tenant-purge/partial-path-clear" : "tenant-purge/uncleared-state",
    severity: "error",
    location: cell.location,
    stateName: cell.name,
    level,
    message: partial
      ? `State cell '${cell.name}' (${cell.kind}) is cleared only on some reset paths.`
      : `State cell '${cell.name}' (${cell.kind}) violates 2-tenant non-interference after '${boundaryLabel}()'.`,
    witnessSteps: [
      `1. Tenant A: writes secret data into '${cell.name}' (${cell.kind}) at ${cell.location}`,
      `2. Switch A->B: invokes '${boundaryLabel}()'${partial ? " along a path skipping clear" : " without clearing"} '${cell.name}'`,
      `3. Non-Interference Violation: retained unkeyed state '${cell.name}' survives the session boundary`,
      `4. Tenant B Observes: Tenant B reads Tenant A data from '${cell.name}'`,
    ],
  }
}
export const evalCell = async (cell: TenantStateCell, boundaryLabel: string, z3Opts: SmtRunOptions, findings: TenantPurgeFinding[], proved: ReceiptClaim[]): Promise<boolean> => {
  const smt = await runZ3Smt2(buildCellNonInterferenceSmt(cell), { ...z3Opts, ruleId: "deep-security/tenant-purge" })
  const isSmt = any(smt.status === "sat", smt.status === "unsat")
  const level: ProofLevel = isSmt ? "smt-proved" : "static-ir-proved"
  if (any(smt.status === "sat", all(!isSmt, !cell.clearedAllPaths, !cell.keyedByTenant))) findings.push(cellFinding(cell, boundaryLabel, level))
  else
    proved.push({
      subject: cell.name,
      property: "tenant-purge-2-safety",
      level,
      detail: cell.keyedByTenant ? "keyed by tenant/org/user ID" : `cleared on all paths of ${cell.clearTargets.join(", ")}`,
    })
  return isSmt
}
export const evalAsync = async (site: AsyncWriteSite, boundaryLabel: string, z3Opts: SmtRunOptions, findings: TenantPurgeFinding[], proved: ReceiptClaim[]): Promise<boolean> => {
  const smt = await runZ3Smt2(buildAsyncInterferenceSmt(site), { ...z3Opts, ruleId: "deep-security/tenant-purge-async" })
  const isSmt = any(smt.status === "sat", smt.status === "unsat")
  const level: ProofLevel = isSmt ? "smt-proved" : "static-ir-proved"
  const violated = any(smt.status === "sat", all(!isSmt, !site.guardedByAbortOrEpoch, !site.keyedByTenant))
  if (violated) {
    findings.push({
      code: "tenant-purge/stale-async-write",
      severity: "error",
      location: site.location,
      stateName: site.targetName,
      level,
      message: `In-flight ${site.source} callback mutates '${site.targetName}' without an AbortSignal or monotonic epoch guard.`,
      witnessSteps: [
        `1. Tenant A: starts ${site.source} request at ${site.location} (epoch 1)`,
        `2. Switch A->B: invokes '${boundaryLabel}()' while request is in flight (epoch advances to 2)`,
        `3. Async Resolve: Tenant A ${site.source} response commits without AbortSignal/epoch check`,
        `4. Tenant B Observes: callback overwrites '${site.targetName}' with Tenant A data`,
      ],
    })
  } else
    proved.push({
      subject: `${site.source}:${site.targetName}`,
      property: "async-tenant-epoch-guard",
      level,
      detail: site.keyedByTenant ? "keyed write" : "guarded by AbortSignal or monotonic epoch",
    })
  return isSmt
}

export const finalizeTenantReport = (
  stateCells: readonly TenantStateCell[],
  boundaries: readonly BoundaryFunctionInfo[],
  asyncWrites: readonly AsyncWriteSite[],
  findings: readonly TenantPurgeFinding[],
  proved: readonly ReceiptClaim[],
  proofLevel: ProofLevel
): TenantPurgeReport => {
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Server-side HTTP caches and CDN edge storage",
      reason: "2-tenant non-interference hyperproperty covers browser memory, storage APIs, and async callbacks.",
      mitigation: "Pair with rsc-boundary verification and Cache-Control: private.",
    },
  ]
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: "error",
    code: f.code,
    location: f.location,
    message: f.message,
    level: f.level,
    counterexample: f.witnessSteps.join(" -> "),
  }))
  const receipt = createReceipt({ target: "tenant-purge", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })
  return { ok: findings.length === 0, proofLevel, stateCells, boundaryFunctions: boundaries.map((b) => b.name), asyncWrites, findings, proved, receipts: [receipt], trustBoundary }
}

const HOOK_SETTER_CALLEES = new Set(["useState", "useReducer", "React.useState", "React.useReducer"])

export const collectHookSetters = (ts: typeof tsModule, sf: tsModule.SourceFile): Set<string> => {
  const out = new Set<string>()
  const walk = (n: tsModule.Node): void => {
    if (
      ts.isVariableDeclaration(n) &&
      ts.isArrayBindingPattern(n.name) &&
      n.initializer !== undefined &&
      ts.isCallExpression(n.initializer) &&
      HOOK_SETTER_CALLEES.has(n.initializer.expression.getText(sf))
    ) {
      const s = n.name.elements[1]
      if (s !== undefined && ts.isBindingElement(s) && ts.isIdentifier(s.name)) out.add(s.name.text)
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return out
}

export const collectLocalDeclaredIds = (ts: typeof tsModule, scope: tsModule.Node): Set<string> => {
  const out = new Set<string>()
  const walk = (n: tsModule.Node): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) out.add(n.name.text)
    if (ts.isParameter(n) && ts.isIdentifier(n.name)) out.add(n.name.text)
    ts.forEachChild(n, walk)
  }
  walk(scope)
  return out
}
