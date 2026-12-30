/**
 * Pure LemmaScript-proved rules for browser geometry, WCAG contrast,
 * mobile touch targets, control overlap, and viewport overflow.
 */

/** Return true when a computed WCAG contrast ratio satisfies AA thresholds. */
export const contrastRatioOk = (ratio: number, isLargeText: boolean): boolean => {
  //@ ensures isLargeText ==> \result == (ratio >= 3)
  //@ ensures !isLargeText ==> \result == (ratio >= 4.5)
  return isLargeText ? ratio >= 3 : ratio >= 4.5
}

/** Return true when an interactive target meets minimum touch dimensions (`24px` on mobile). */
export const meetsTouchTarget = (width: number, height: number, isMobile: boolean): boolean => {
  //@ ensures !isMobile ==> \result == (width > 0 && height > 0)
  //@ ensures isMobile ==> \result == (width >= 24 && height >= 24)
  if (isMobile) return width >= 24 && height >= 24
  return width > 0 && height > 0
}

/** Return true when two axis-aligned boxes share strictly positive interior area. */
export const boxesOverlap = (
  ax1: number,
  ay1: number,
  ax2: number,
  ay2: number,
  bx1: number,
  by1: number,
  bx2: number,
  by2: number
): boolean => {
  //@ ensures \result == (ax1 < bx2 && bx1 < ax2 && ay1 < by2 && by1 < ay2)
  return ax1 < bx2 && bx1 < ax2 && ay1 < by2 && by1 < ay2
}

/** Return true when horizontal document scroll width exceeds client viewport width. */
export const hasHorizontalOverflow = (scrollWidth: number, clientWidth: number): boolean => {
  //@ ensures \result == (scrollWidth > clientWidth)
  return scrollWidth > clientWidth
}
