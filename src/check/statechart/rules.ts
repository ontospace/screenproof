/**
 * Pure LemmaScript-proved rules for hierarchical/parallel statechart verification.
 * Every function uses flat primitives, arrays, and explicit loop invariants.
 */

/** Return true when `initialId` appears in `nodeIds`. */
export const isValidInitialState = (nodeIds: readonly string[], initialId: string): boolean => {
  //@ ensures \result == nodeIds.includes(initialId)
  return nodeIds.includes(initialId)
}

/** Return true when at least one transition starts at `nodeId`. */
export const hasOutgoingEdge = (fromIds: readonly string[], nodeId: string): boolean => {
  //@ ensures \result == fromIds.includes(nodeId)
  return fromIds.includes(nodeId)
}

/** Return true when `transitionFrom` belongs to an ancestor of the current state. */
export const isInheritedFromAncestor = (ancestorIds: readonly string[], transitionFrom: string): boolean => {
  //@ ensures \result == ancestorIds.includes(transitionFrom)
  return ancestorIds.includes(transitionFrom)
}

/** Return true when a non-terminal atomic state has no direct or inherited outgoing transition. */
export const isDeadEnd = (isAtomic: boolean, isTerminal: boolean, hasDirectOrInheritedOutgoing: boolean): boolean => {
  //@ ensures \result == (isAtomic && !isTerminal && !hasDirectOrInheritedOutgoing)
  return isAtomic && !isTerminal && !hasDirectOrInheritedOutgoing
}

/** Count how many entries in `severities` equal `targetSeverity`. */
export const countFindingsBySeverity = (severities: readonly string[], targetSeverity: string): number => {
  //@ ensures 0 <= \result && \result <= severities.length
  let count = 0
  for (let i = 0; i < severities.length; i++) {
    //@ invariant 0 <= i && i <= severities.length
    //@ invariant 0 <= count && count <= i
    if (severities[i] === targetSeverity) {
      count = count + 1
    }
  }
  return count
}

/** Return true when a statechart report has zero error findings. */
export const isStatechartClean = (errorCount: number): boolean => {
  //@ ensures \result == (errorCount <= 0)
  return errorCount <= 0
}

/** Return true when product expansion reached or exceeded `maxConfigurations`. */
export const isConfigurationCapExceeded = (count: number, maxConfigurations: number): boolean => {
  //@ ensures \result == (count >= maxConfigurations)
  return count >= maxConfigurations
}
