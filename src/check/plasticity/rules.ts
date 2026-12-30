/**
 * Pure LemmaScript-proved rules for P10 weak bisimulation plasticity checks.
 */

/** Return true when two states reside in the same equivalence partition block. */
export const isSameBlock = (blockA: number, blockB: number): boolean => {
  //@ ensures \result == (blockA == blockB)
  return blockA === blockB
}

/** Return true when a plasticity equivalence check has zero mismatches. */
export const isPlasticityClean = (mismatchCount: number): boolean => {
  //@ ensures \result == (mismatchCount <= 0)
  return mismatchCount <= 0
}
