// Shared helpers reused across Screenproof built-in framework plugins.
import type { ReceiptFinding } from "../receipt"
import type { VcCache } from "../verify/cache"
import type { FrameworkComposeOptions } from "./compose-helpers"
import type { FrameworkVerifyContext, FrameworkVerifyOutput } from "./types"

/** Return true when `onlyFiles` is unset or includes the relative file path. */
export const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

/** Construct a fresh empty framework verification output. */
export const emptyVerifyOutput = (): FrameworkVerifyOutput => ({ findings: [], proved: [], coveredRuleIds: new Set<string>(), trustBoundary: [] })

/** Forward optional execution context fields into framework composer options without hardcoded defaults. */
export const makePluginComposeOpts = (ctx: FrameworkVerifyContext, cache: VcCache): FrameworkComposeOptions => ({
  cache,
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
})

/** Read optional custom auth-function names from `ctx.options.authFunctions`. */
export const readAuthFunctions = (ctx: FrameworkVerifyContext): readonly string[] | undefined => {
  const raw = ctx.options?.authFunctions
  return Array.isArray(raw) && raw.every((item): item is string => typeof item === "string") && raw.length > 0 ? raw : undefined
}

/** Narrow a rule diagnostic severity string to a receipt finding severity. */
export const toFindingSeverity = (severity: string): ReceiptFinding["severity"] => (severity === "error" ? "error" : "warning")
