// Sanitizes solver counterexamples for framework checks, rejecting raw Dafny kernel identifiers.
import { sanitizeSolverCounterexample } from "../verify/counterexample-human"

const RAW_DAFNY_RE =
  /\b(?:StepMonotoneCycle|IsAcyclicFlush|ShouldBailout|EvalDerivedOp|AsyncBoundarySafe|DeliverSignal|CleanupContractSafe|WriteReactive|DerivedCycle|DirectCycle|AfterAwait|Ref\(\d+\)|call_arg_[A-Za-z0-9_]+|unauthWrites\s*==|effectsApplied\s*==|leakedOpen\s*=|queryAfterTerminal\s*=|lateHooks\s*==|untrackedReads\s*==|authChecked\s*==)\b/

const isUsableCounterexample = (length: number, hasRawDafny: boolean): boolean => {
  //@ ensures \result == (length > 0 && !hasRawDafny)
  return length > 0 && !hasRawDafny
}

const pickNonEmptyCounterexample = (primary: string, fallback: string): string => {
  //@ ensures primary.length > 0 ==> \result == primary
  //@ ensures primary.length == 0 ==> \result == fallback
  return primary.length > 0 ? primary : fallback
}

const cleanText = (text: string | undefined): string | undefined => {
  if (text === undefined) return undefined
  const trimmed = text.trim()
  return isUsableCounterexample(trimmed.length, RAW_DAFNY_RE.test(trimmed)) ? trimmed : undefined
}

/** Prefer sanitized solver output when human-readable; fall back to clean source-level prose. */
export const pickFrameworkCounterexample = (solverRaw: string | undefined, fallbackProse: string | undefined): string | undefined => {
  const sanitized = cleanText(sanitizeSolverCounterexample(solverRaw))
  const fallback = cleanText(fallbackProse)
  const chosen = pickNonEmptyCounterexample(sanitized ?? "", fallback ?? "")
  return chosen.length > 0 ? chosen : undefined
}
