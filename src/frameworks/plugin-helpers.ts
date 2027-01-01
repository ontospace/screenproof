// Shared helpers reused across Screenproof built-in framework plugins.
import type { RuleDiagnostic } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding } from "../receipt"
import type { VcCache } from "../verify/cache"
import type { ComposeKernelResult, KernelId } from "../verify/kernel-compose"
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

export interface KernelOutcomeInput {
  readonly ok: boolean
  readonly kernelId: KernelId
  readonly property: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
  readonly locationOverride?: string
  readonly provedDetail: string
  readonly checkedDetail: string
}

/** Record a proved claim or diagnostic finding from a framework kernel composition result. */
export const pushKernelOutcome = (input: KernelOutcomeInput, findings: ReceiptFinding[], proved: ReceiptClaim[]): void => {
  if (input.ok) {
    const level: ReceiptClaim["level"] = input.result.status === "proved" ? "smt-proved" : "static-ir-proved"
    proved.push({
      subject: input.kernelId,
      property: input.property,
      level,
      detail: level === "smt-proved" ? input.provedDetail : input.checkedDetail,
    })
    return
  }
  if (input.diagnostic === undefined) return
  findings.push({
    severity: toFindingSeverity(input.diagnostic.severity),
    code: input.diagnostic.ruleId,
    location: input.locationOverride ?? input.diagnostic.location,
    message: input.diagnostic.message,
    level: input.diagnostic.proofLevel,
  })
}
