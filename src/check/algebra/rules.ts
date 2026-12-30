/**
 * Pure LemmaScript-proved rules for P5 algebraic law and currency safety checks.
 */

/** Return true when total paginated item count matches the source collection length. */
export const isPaginationConserved = (pageTotal: number, sourceLength: number): boolean => {
  //@ ensures \result == (pageTotal == sourceLength)
  return pageTotal === sourceLength
}

/** Return true when a violation list has zero entries. */
export const isAlgebraClean = (violationCount: number): boolean => {
  //@ ensures \result == (violationCount <= 0)
  return violationCount <= 0
}

/** Return true when `subsetCount` does not exceed `supersetCount`. */
export const isSubsetSizeValid = (subsetCount: number, supersetCount: number): boolean => {
  //@ ensures \result == (0 <= subsetCount && subsetCount <= supersetCount)
  return 0 <= subsetCount && subsetCount <= supersetCount
}

/** Return true when a currency integer stays within safe bounds. */
export const isWithinSafeRange = (value: number, minSafe: number, maxSafe: number): boolean => {
  //@ ensures \result == (minSafe <= value && value <= maxSafe)
  return minSafe <= value && value <= maxSafe
}
