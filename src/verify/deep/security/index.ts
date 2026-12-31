// lemmascript-exempt(io-adapter): Barrel and orchestrator for the deep security formal verification suite.
import type tsModule from "typescript"
import type { ProofLevel, ReceiptClaim, TrustBoundaryItem, VerificationReceipt } from "../../../receipt"
import { createAstCache, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { verifyAuthProtocol, type AuthProtocolFinding, type AuthProtocolReport } from "./auth-protocol"
import { verifyPermissionXsLeak, type PermissionXsLeakFinding, type PermissionXsLeakReport } from "./permission-xsleak"
import { verifyRscBoundary, type RscBoundaryFinding, type RscBoundaryReport } from "./rsc-boundary"
import { verifyTenantPurge, type TenantPurgeFinding, type TenantPurgeReport } from "./tenant-purge"

export interface SecurityDeepSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: tsModule.SourceFile
}

export interface SecurityDeepOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
}

export type SecurityDeepFinding = TenantPurgeFinding | RscBoundaryFinding | AuthProtocolFinding | PermissionXsLeakFinding

export interface SecurityDeepReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SecurityDeepFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly tenantPurge: TenantPurgeReport
  readonly rscBoundary: RscBoundaryReport
  readonly authProtocol: AuthProtocolReport
  readonly permissionXsLeak: PermissionXsLeakReport
}

const resolveSecOpts = async (options: SecurityDeepOptions): Promise<SecurityDeepOptions> => {
  if (options.astCache !== undefined) return options
  const ts = await loadTypeScript()
  return ts !== undefined ? { ...options, astCache: createAstCache(ts) } : options
}

/** Run all four deep security formal verifiers and return a unified receipt-backed report. */
export const verifySecurityDeep = async (sources: readonly SecurityDeepSource[], options: SecurityDeepOptions = {}): Promise<SecurityDeepReport> => {
  const sharedOptions = await resolveSecOpts(options)
  const [tenantPurge, rscBoundary, authProtocol, permissionXsLeak] = await Promise.all([
    verifyTenantPurge(sources, sharedOptions),
    verifyRscBoundary(sources, sharedOptions),
    verifyAuthProtocol(sources, sharedOptions),
    verifyPermissionXsLeak(sources, sharedOptions),
  ])

  const findings: readonly SecurityDeepFinding[] = [...tenantPurge.findings, ...rscBoundary.findings, ...authProtocol.findings, ...permissionXsLeak.findings]
  const proved: readonly ReceiptClaim[] = [...tenantPurge.proved, ...rscBoundary.proved, ...authProtocol.proved, ...permissionXsLeak.proved]
  const receipts: readonly VerificationReceipt[] = [...tenantPurge.receipts, ...rscBoundary.receipts, ...authProtocol.receipts, ...permissionXsLeak.receipts]
  const trustBoundary: readonly TrustBoundaryItem[] = [...tenantPurge.trustBoundary, ...rscBoundary.trustBoundary, ...authProtocol.trustBoundary, ...permissionXsLeak.trustBoundary]
  const allSmt = [tenantPurge, rscBoundary, authProtocol, permissionXsLeak].every((r) => r.proofLevel === "smt-proved")

  return {
    ok: findings.length === 0,
    proofLevel: allSmt ? "smt-proved" : "static-ir-proved",
    findings,
    proved,
    receipts,
    trustBoundary,
    tenantPurge,
    rscBoundary,
    authProtocol,
    permissionXsLeak,
  }
}

export {
  verifyAuthProtocol,
  type AuthProtocolFinding,
  type AuthProtocolFindingCode,
  type AuthProtocolOptions,
  type AuthProtocolReport,
  type AuthProtocolSource,
} from "./auth-protocol"
export {
  verifyPermissionXsLeak,
  type EndpointCallSite,
  type PermissionSource,
  type PermissionXsLeakCode,
  type PermissionXsLeakFinding,
  type PermissionXsLeakOptions,
  type PermissionXsLeakReport,
} from "./permission-xsleak"
export {
  verifyRscBoundary,
  type CachedReadSite,
  type RscBoundaryFinding,
  type RscBoundaryOptions,
  type RscBoundaryReport,
  type RscSource,
  type ServerMutationSite,
  type SymbolicTagPattern,
} from "./rsc-boundary"
export {
  verifyTenantPurge,
  type AsyncWriteSite,
  type TenantPurgeFinding,
  type TenantPurgeOptions,
  type TenantPurgeReport,
  type TenantPurgeSource,
  type TenantStateCell,
  type TenantStateKind,
} from "./tenant-purge"
