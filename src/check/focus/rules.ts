/**
 * Pure LemmaScript-proved rules for P4 focus-trap/return-target and P16a Focus-Cliff checks.
 */

/** Return true when a focus scope traps focus (cannot reach any outside node). */
export const isFocusTrap = (isScoped: boolean, canEscape: boolean): boolean => {
  //@ ensures \result == (isScoped && !canEscape)
  return isScoped && !canEscape
}

/** Return true when a modal/dialog return target is declared, present, focusable, and not body. */
export const isValidReturnTarget = (present: boolean, isFocusable: boolean, isBodyFallback: boolean): boolean => {
  //@ ensures \result == (present && isFocusable && !isBodyFallback)
  return present && isFocusable && !isBodyFallback
}

/** Return true when unmounting the currently focused element drops focus to <body>. */
export const isFocusCliffOnUnmount = (focusedInUnmountedSubtree: boolean, hasValidFallback: boolean): boolean => {
  //@ ensures \result == (focusedInUnmountedSubtree && !hasValidFallback)
  return focusedInUnmountedSubtree && !hasValidFallback
}

/** Return true when a focus verification report has zero errors. */
export const isFocusReportClean = (errorCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0)
  return errorCount <= 0
}
