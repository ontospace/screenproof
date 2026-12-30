/**
 * Pure LemmaScript-proved rules for P7 declarative RouteTable verification.
 */

/** Return true when a route verification report has zero errors. */
export const isRouteReportClean = (errorCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0)
  return errorCount <= 0
}

/** Return true when `routeIndex` is strictly before `otherIndex`. */
export const shadowsEarlier = (routeIndex: number, otherIndex: number): boolean => {
  //@ ensures \result == (routeIndex < otherIndex)
  return routeIndex < otherIndex
}

/** Return true when both segment counts match and are non-negative. */
export const sameSegmentCount = (a: number, b: number): boolean => {
  //@ ensures \result == (a >= 0 && a == b)
  return a >= 0 && a === b
}
