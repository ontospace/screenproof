// lemmascript-exempt(io-adapter): Statechart behavioral diff and EICS '14 cross-platform plasticity equivalence checker.
import { verifyStatechart } from "./verify"
import type { PlasticityReport, Statechart, StatechartDiff } from "./types"

const actionSetOf = (chart: Statechart): Set<string> => {
  const actions = new Set<string>(chart.expectedActions ?? [])
  for (const tx of chart.transitions) {
    if (tx.actionKey !== undefined) actions.add(tx.actionKey)
  }
  return actions
}

const recoveryActionsOf = (chart: Statechart): Set<string> => {
  const out = new Set<string>()
  for (const tx of chart.transitions) {
    if (tx.kind === "recovery" && tx.actionKey !== undefined) out.add(tx.actionKey)
  }
  return out
}

const setDiff = (left: ReadonlySet<string>, right: ReadonlySet<string>): string[] => [...left].filter((x) => !right.has(x)).sort()

/** Compute structural and dead-end differences between two versions of a statechart. */
export const diffStatecharts = (before: Statechart, after: Statechart): StatechartDiff => {
  const beforeStates = new Set(before.nodes.map((n) => n.id))
  const afterStates = new Set(after.nodes.map((n) => n.id))
  const beforeActions = actionSetOf(before)
  const afterActions = actionSetOf(after)
  const beforeDead = new Set(verifyStatechart(before).deadEndNodes)
  const afterDead = new Set(verifyStatechart(after).deadEndNodes)

  const addedStates = setDiff(afterStates, beforeStates)
  const removedStates = setDiff(beforeStates, afterStates)
  const addedActions = setDiff(afterActions, beforeActions)
  const removedActions = setDiff(beforeActions, afterActions)
  const addedDeadEnds = setDiff(afterDead, beforeDead)
  const resolvedDeadEnds = setDiff(beforeDead, afterDead)
  const equivalent =
    addedStates.length === 0 &&
    removedStates.length === 0 &&
    addedActions.length === 0 &&
    removedActions.length === 0 &&
    addedDeadEnds.length === 0 &&
    resolvedDeadEnds.length === 0
  return { addedStates, removedStates, addedActions, removedActions, addedDeadEnds, resolvedDeadEnds, equivalent }
}

/** Check EICS '14 plasticity equivalence: confirm two platform surfaces expose the same permitted actions and recovery paths. */
export const checkPlasticityEquivalence = (surfaceA: Statechart, surfaceB: Statechart): PlasticityReport => {
  const actionsA = actionSetOf(surfaceA)
  const actionsB = actionSetOf(surfaceB)
  const missingInB = setDiff(actionsA, actionsB)
  const missingInA = setDiff(actionsB, actionsA)
  const recA = recoveryActionsOf(surfaceA)
  const recB = recoveryActionsOf(surfaceB)
  const recoveryMismatch = [...new Set([...setDiff(recA, recB), ...setDiff(recB, recA)])].sort()
  return {
    ok: missingInA.length === 0 && missingInB.length === 0 && recoveryMismatch.length === 0,
    surfaceA: surfaceA.id,
    surfaceB: surfaceB.id,
    missingInB,
    missingInA,
    recoveryMismatch,
  }
}
