/**
 * Pure LemmaScript-proved rules for the Gradual Verification Ladder,
 * bounded message logs, and verification receipt verdicts.
 */

export type GradualLevel = "smt-proved" | "property-checked" | "runtime-monitored" | "unverified"

/** Pick the highest verification level achieved for a UI state machine module. */
export const selectGradualLevel = (smtProved: boolean, propertyPassed: boolean, propertyRuns: number, monitorEnabled: boolean): GradualLevel => {
  //@ ensures smtProved ==> \result == "smt-proved"
  //@ ensures (!smtProved && propertyPassed && propertyRuns > 0) ==> \result == "property-checked"
  //@ ensures (!smtProved && (!propertyPassed || propertyRuns <= 0) && monitorEnabled) ==> \result == "runtime-monitored"
  //@ ensures (!smtProved && (!propertyPassed || propertyRuns <= 0) && !monitorEnabled) ==> \result == "unverified"
  if (smtProved) return "smt-proved"
  if (propertyPassed && propertyRuns > 0) return "property-checked"
  if (monitorEnabled) return "runtime-monitored"
  return "unverified"
}

/** Return true when a bounded message log still has room for one more entry. */
export const shouldAcceptLogEntry = (maxEntries: number, currentLength: number): boolean => {
  //@ ensures \result == (maxEntries > 0 && currentLength < maxEntries)
  return maxEntries > 0 && currentLength < maxEntries
}

/** Advance a monotonic message log sequence counter. */
export const nextSequence = (current: number): number => {
  //@ requires current >= 0
  //@ requires current < 9007199254740991
  //@ ensures \result == current + 1
  return current + 1
}

/** Return true when a verification receipt has zero errors and zero failed checks. */
export const receiptPassed = (errorCount: number, failedCheckCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0 && failedCheckCount <= 0)
  return errorCount <= 0 && failedCheckCount <= 0
}
