/**
 * Pure LemmaScript-proved rules for P8a i18n catalog and CLDR plural verification.
 */

/** Return true when an i18n verification report has zero errors. */
export const isI18nReportClean = (errorCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0)
  return errorCount <= 0
}

/** Return true when `presentCount` covers at least `requiredCount` items. */
export const hasEnoughEntries = (presentCount: number, requiredCount: number): boolean => {
  //@ ensures \result == (presentCount >= requiredCount)
  return presentCount >= requiredCount
}
