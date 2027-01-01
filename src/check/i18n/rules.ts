/** A report needs positive coverage and no failed or unresolved obligations.
 * Warnings alone do not block an otherwise complete report. */
export const canCertifyCatalog = (checked: number, hasBlocker: boolean): boolean => {
  //@ ensures \result ==> checked > 0
  //@ ensures \result ==> !hasBlocker
  //@ ensures checked > 0 && !hasBlocker ==> \result
  return checked > 0 && !hasBlocker
}
