/**
 * Pure LemmaScript-proved rules for P6 async session-type protocol verification.
 */

/** Return true when two session action directions are duals (send vs recv). */
export const isDualDirection = (dirA: string, dirB: string): boolean => {
  //@ ensures \result == ((dirA == "send" && dirB == "recv") || (dirA == "recv" && dirB == "send"))
  return (dirA === "send" && dirB === "recv") || (dirA === "recv" && dirB === "send")
}

/** Return true when a session protocol report has zero errors. */
export const isProtocolClean = (errorCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0)
  return errorCount <= 0
}

/** Return true when a bounded channel queue exceeded `maxDepth`. */
export const isQueueCapExceeded = (depth: number, maxDepth: number): boolean => {
  //@ ensures \result == (depth > maxDepth)
  return depth > maxDepth
}
