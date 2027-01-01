// Shared Bayleaf/Z3 composition helpers reused across Screenproof framework composers.
import type { RuleDiagnostic } from "../kernel/types"
import type { BayleafBackend, BayleafMemberOutcome } from "../verify/bayleaf"
import type { VcCache } from "../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult, type KernelId } from "../verify/kernel-compose"
import { formatBranchCounterexample, type CfgLowering } from "../verify/symbolic-cfg"
import { pickFrameworkCounterexample } from "./ce-clean"

/** Common execution options forwarded by all framework kernel composers. */
export interface FrameworkComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

/** Optional Bayleaf/Z3 forwarding fields, preserving single-source timeout forwarding with zero defaults. */
export const optComposeFields = (opts: FrameworkComposeOptions): Partial<Pick<FrameworkComposeOptions, "backend" | "cache" | "signal" | "timeoutMs">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
})

/** Optional Z3 forwarding fields (`timeoutMs`, `cache`, `signal`) with zero hardcoded defaults. */
export const optZ3Fields = (opts: FrameworkComposeOptions): Partial<Pick<FrameworkComposeOptions, "timeoutMs" | "cache" | "signal">> => ({
  ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

/** Run `proveAgainstFrameworkKernel` forwarding optional compose options without injecting defaults. */
export const runFrameworkKernel = (
  kernelId: KernelId,
  userModuleName: string,
  userModuleSource: string,
  ruleId: string,
  opts: FrameworkComposeOptions
): Promise<ComposeKernelResult> => proveAgainstFrameworkKernel({ kernelId, userModuleName, userModuleSource, ruleId, ...optComposeFields(opts) })

/** Return `{ counterexample }` only when defined. */
export const optCounterexample = (ce: string | undefined): { readonly counterexample?: string } => (ce !== undefined ? { counterexample: ce } : {})

/** Return the failure message without appending a duplicate counterexample (renderers show `finding.counterexample` separately). */
export const formatFailureMessage = (message: string, _ce: string | undefined): string => message

/** Map a kernel composition status to its proof level (`smt-proved` for proved/refuted, else `static-ir-proved`). */
export const mapComposeProofLevel = (res: ComposeKernelResult): RuleDiagnostic["proofLevel"] =>
  res.status === "proved" || res.status === "refuted" ? "smt-proved" : "static-ir-proved"

/** Sanitize an arbitrary label into a valid Dafny identifier. */
export const safeDafnyIdent = (raw: string, fallback: string): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+|_+$/g, "")
  if (cleaned.length === 0) return fallback
  return /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned
}

/** Look up a Bayleaf member outcome by short member name, optionally preferring an exact `moduleName.name` match. */
export const findBayleafMember = (members: readonly BayleafMemberOutcome[], name: string, moduleName?: string): BayleafMemberOutcome | undefined => {
  if (moduleName !== undefined) {
    const qualified = `${moduleName}.${name}`
    return members.find((m) => m.name === qualified) ?? members.find((m) => m.name === name)
  }
  return members.find((m) => m.name === name || m.name.endsWith(`.${name}`))
}

/** Index Bayleaf member outcomes into a lookup map for repeated lookups in a batch. */
export const indexBayleafMembers = (members: readonly BayleafMemberOutcome[]): ReadonlyMap<string, BayleafMemberOutcome> => new Map(members.map((m) => [m.name, m]))

/** Format a symbolic CFG branch counterexample when available, otherwise sanitize the raw counterexample or fallback. */
export const cleanCfgCounterexample = (cfg: CfgLowering | undefined, memberCe: string | undefined, fallbackCe: string | undefined, defaultFallback: string): string | undefined => {
  if (cfg !== undefined && !cfg.overBudget && memberCe !== undefined) {
    const formatted = formatBranchCounterexample(cfg, memberCe, fallbackCe ?? defaultFallback)
    if (formatted.startsWith("when ")) return formatted
  }
  return pickFrameworkCounterexample(memberCe, fallbackCe)
}
