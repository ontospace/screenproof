// Shared typed Z3 option builder for deep security verifiers.
import type { VcCache } from "../../cache"
import type { SmtRunOptions } from "../../smt"

export interface SecurityZ3InputOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

/** Build `runZ3Smt2` options forwarding only explicitly provided fields (no hardcoded timeout fallback). */
export const buildSecurityZ3Opts = (options: SecurityZ3InputOptions, logic?: string): SmtRunOptions => ({
  ...(logic !== undefined ? { logic } : {}),
  ...(options.z3Path !== undefined ? { z3Path: options.z3Path } : {}),
  ...(options.timeoutMs !== undefined ? { timeoutMs: options.timeoutMs } : {}),
  ...(options.cache !== undefined ? { cache: options.cache } : {}),
  ...(options.signal !== undefined ? { signal: options.signal } : {}),
})
