/**
 * Pure LemmaScript-proved validators for plugin option schemas and numeric bounds.
 */

/** Return true when a numeric option falls inside optional inclusive bounds. */
export const isNumberInBounds = (value: number, hasMin: boolean, min: number, hasMax: boolean, max: number): boolean => {
  //@ ensures hasMin && value < min ==> !\result
  //@ ensures hasMax && value > max ==> !\result
  //@ ensures (!hasMin || value >= min) && (!hasMax || value <= max) ==> \result
  if (hasMin && value < min) return false
  if (hasMax && value > max) return false
  return true
}

/** Return true when an unknown property is allowed under `additionalProperties`. */
export const allowsAdditionalProperty = (known: boolean, additionalAllowed: boolean): boolean => {
  //@ ensures \result == (known || additionalAllowed)
  return known || additionalAllowed
}

/** Return true when a required field satisfies presence checks. */
export const satisfiesRequired = (required: boolean, present: boolean): boolean => {
  //@ ensures \result == (!required || present)
  return !required || present
}

/** Return true when a rule should run given its effective severity and applicability. */
export const shouldExecuteRule = (severityCode: number, applies: boolean): boolean => {
  //@ ensures \result == (severityCode > 0 && applies)
  return severityCode > 0 && applies
}

/** Return true when a claimed proof level requires a solver receipt token. */
export const requiresSolverReceipt = (levelCode: number): boolean => {
  //@ ensures \result == (levelCode == 1)
  return levelCode === 1
}
