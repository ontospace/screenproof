// Single source of truth for solver query timeout defaults and CLI flag parsing.

/** Default per-query timeout (ms) for Z3 SMT and Bayleaf/Dafny solver invocations. */
export const DEFAULT_SOLVER_TIMEOUT_MS = 40_000

const TIMEOUT_FLAG_RE = /^(\d+)(ms|s)?$/i

/** Parse a `--timeout` value such as `"45000"`, `"30000ms"`, or `"45s"` into positive integer milliseconds. */
export const parseTimeoutFlag = (raw: string): number | undefined => {
  const match = TIMEOUT_FLAG_RE.exec(raw.trim())
  if (match === null) return undefined
  const amount = Number(match[1])
  if (!Number.isSafeInteger(amount) || amount <= 0) return undefined
  const ms = match[2]?.toLowerCase() === "s" ? amount * 1000 : amount
  return Number.isSafeInteger(ms) && ms > 0 ? ms : undefined
}
