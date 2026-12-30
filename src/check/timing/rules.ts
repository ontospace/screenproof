/**
 * Pure LemmaScript-proved rules for P9 DBM timed automata verification.
 */

/** Return true when a zone count reached or exceeded `maxZones`. */
export const isZoneCapExceeded = (zoneCount: number, maxZones: number): boolean => {
  //@ ensures \result == (zoneCount >= maxZones)
  return zoneCount >= maxZones
}

/** Return true when a timing bound comparison `(v1, s1) <= (v2, s2)` holds (s=true means strict `<`). */
export const isBoundLessOrEqual = (v1: number, s1: boolean, v2: number, s2: boolean): boolean => {
  //@ ensures \result == (v1 < v2 || (v1 == v2 && (s1 || !s2)))
  return v1 < v2 || (v1 === v2 && (s1 || !s2))
}

/** Return true when a timing verification report has zero errors. */
export const isTimingClean = (errorCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0)
  return errorCount <= 0
}
