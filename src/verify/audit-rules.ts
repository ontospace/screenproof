/**
 * Pure LemmaScript-proved rules for static JSX/TS safety checks,
 * branch-budget auditing, and HTML/script hazard detection.
 */

/** Return true when an HTML element tag is a native interactive control. */
export const isNativeInteractiveTag = (tag: string): boolean => {
  //@ ensures \result == (tag == "button" || tag == "a" || tag == "input" || tag == "select" || tag == "textarea" || tag == "summary" || tag == "option" || tag == "label")
  return (
    tag === "button" ||
    tag === "a" ||
    tag === "input" ||
    tag === "select" ||
    tag === "textarea" ||
    tag === "summary" ||
    tag === "option" ||
    tag === "label"
  )
}

/** Return true when a code line uses `dangerouslySetInnerHTML`. */
export const hasDangerousInnerHtml = (line: string): boolean => {
  //@ ensures \result == line.includes("dangerouslySetInnerHTML")
  return line.includes("dangerouslySetInnerHTML")
}

/** Return true when a code or asset snippet contains a `javascript:` URL scheme. */
export const hasJavascriptUrl = (text: string): boolean => {
  //@ ensures \result == (text.includes("javascript:") || text.includes("JAVASCRIPT:"))
  return text.includes("javascript:") || text.includes("JAVASCRIPT:")
}

/** Return true when a component file exceeds the configured branching budget. */
export const exceedsBranchBudget = (branchCount: number, maxBranches: number): boolean => {
  //@ ensures \result == (maxBranches >= 0 && branchCount > maxBranches)
  return maxBranches >= 0 && branchCount > maxBranches
}
