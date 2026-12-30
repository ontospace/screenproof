// lemmascript-exempt(io-adapter): Structural and behavioral statechart diff helper.
import { verifyStatechart } from "./verify"
import type { Statechart, StatechartDiff, StatechartOptions } from "./types"

const actionSetOf = (chart: Statechart): Set<string> => {
  const actions = new Set<string>(chart.expectedActions ?? [])
  for (const tx of chart.transitions) {
    if (tx.actionKey !== undefined) actions.add(tx.actionKey)
  }
  return actions
}

const transitionSigSetOf = (chart: Statechart): Set<string> => {
  const out = new Set<string>()
  for (const tx of chart.transitions) {
    out.add(`${tx.from}--${tx.event}-->${tx.to}`)
  }
  return out
}

const setDiff = (left: ReadonlySet<string>, right: ReadonlySet<string>): string[] => [...left].filter((x) => !right.has(x)).sort()

/** Compute structural, transition, action, and dead-end differences between two versions of a statechart. */
export const diffStatecharts = (before: Statechart, after: Statechart, options?: StatechartOptions): StatechartDiff => {
  const beforeStates = new Set(before.nodes.map((n) => n.id))
  const afterStates = new Set(after.nodes.map((n) => n.id))
  const beforeActions = actionSetOf(before)
  const afterActions = actionSetOf(after)
  const beforeDead = new Set(verifyStatechart(before, options).deadEndNodes)
  const afterDead = new Set(verifyStatechart(after, options).deadEndNodes)
  const beforeTx = transitionSigSetOf(before)
  const afterTx = transitionSigSetOf(after)

  const addedStates = setDiff(afterStates, beforeStates)
  const removedStates = setDiff(beforeStates, afterStates)
  const addedActions = setDiff(afterActions, beforeActions)
  const removedActions = setDiff(beforeActions, afterActions)
  const addedDeadEnds = setDiff(afterDead, beforeDead)
  const resolvedDeadEnds = setDiff(beforeDead, afterDead)
  const addedTransitions = setDiff(afterTx, beforeTx)
  const removedTransitions = setDiff(beforeTx, afterTx)
  const equivalent =
    addedStates.length === 0 &&
    removedStates.length === 0 &&
    addedActions.length === 0 &&
    removedActions.length === 0 &&
    addedDeadEnds.length === 0 &&
    resolvedDeadEnds.length === 0 &&
    addedTransitions.length === 0 &&
    removedTransitions.length === 0
  return {
    addedStates,
    removedStates,
    addedActions,
    removedActions,
    addedDeadEnds,
    resolvedDeadEnds,
    addedTransitions,
    removedTransitions,
    equivalent,
  }
}
