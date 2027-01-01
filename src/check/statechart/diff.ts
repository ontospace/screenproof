import { classifyGuard } from "./guards"
import { verifyStatechart } from "./verify"
import type { Statechart, StatechartDiff, StatechartOptions, Transition } from "./types"

const sortedSet = (values: readonly string[] = []): string[] => [...new Set(values)].sort()

const actionSetOf = (chart: Statechart): Set<string> => {
  const actions = new Set(chart.expectedActions ?? [])
  for (const tx of chart.transitions) {
    if (tx.actionKey !== undefined && classifyGuard(tx.guard) !== "never") actions.add(tx.actionKey)
  }
  return actions
}

const transitionShape = (tx: Transition) => {
  const guard = classifyGuard(tx.guard)
  return [tx.from, tx.event, tx.to, tx.kind, tx.actionKey, guard, guard === "opaque" ? tx.guard : undefined]
}

const transitionEntries = (chart: Statechart): Map<string, string> => {
  const frequency = new Map<string, number>()
  const entries = new Map<string, string>()
  for (const tx of chart.transitions) {
    const shape = transitionShape(tx)
    const signature = JSON.stringify(shape)
    const index = frequency.get(signature) ?? 0
    frequency.set(signature, index + 1)
    const key = JSON.stringify([signature, index])
    const ordinary = tx.kind === "normal" && tx.actionKey === undefined && shape[5] === "always" && [tx.from, tx.event, tx.to].every((name) => /^[\w.]+$/.test(name))
    entries.set(key, ordinary ? `${tx.from}--${tx.event}-->${tx.to}` : signature)
  }
  return entries
}

const stateEntries = (chart: Statechart): Map<string, string> =>
  new Map(
    chart.nodes.map((state) => [
      state.id,
      JSON.stringify([
        state.kind,
        state.parent,
        state.initialChild,
        state.history,
        sortedSet(state.tags),
        sortedSet(state.requiredControls),
        state.isTerminal === true,
        state.isRecoveryTarget === true,
      ]),
    ])
  )

const setDiff = (left: Iterable<string>, right: ReadonlySet<string> | ReadonlyMap<string, unknown>): string[] => [...left].filter((value) => !right.has(value)).sort()

/** Compare normalized declarations and confirmed changes in dead ends. */
export const diffStatecharts = (before: Statechart, after: Statechart, options?: StatechartOptions): StatechartDiff => {
  const beforeStates = stateEntries(before)
  const afterStates = stateEntries(after)
  const beforeActions = actionSetOf(before)
  const afterActions = actionSetOf(after)
  const beforeReport = verifyStatechart(before, options)
  const afterReport = verifyStatechart(after, options)
  const inconclusive = beforeReport.inconclusive || afterReport.inconclusive
  const beforeDead = new Set(beforeReport.deadEndNodes)
  const afterDead = new Set(afterReport.deadEndNodes)
  const beforeTx = transitionEntries(before)
  const afterTx = transitionEntries(after)

  const addedStates = setDiff(afterStates.keys(), beforeStates)
  const removedStates = setDiff(beforeStates.keys(), afterStates)
  const changedStates = [...afterStates.keys()].filter((id) => beforeStates.has(id) && beforeStates.get(id) !== afterStates.get(id)).sort()
  const initialChanged = before.initial !== after.initial
  const addedActions = setDiff(afterActions, beforeActions)
  const removedActions = setDiff(beforeActions, afterActions)
  const addedDeadEnds = inconclusive ? [] : setDiff(afterDead, beforeDead)
  const resolvedDeadEnds = inconclusive ? [] : setDiff(beforeDead, afterDead)
  const addedTransitions = setDiff(afterTx.keys(), beforeTx)
    .map((id) => afterTx.get(id)!)
    .sort()
  const removedTransitions = setDiff(beforeTx.keys(), afterTx)
    .map((id) => beforeTx.get(id)!)
    .sort()
  const declarationsChanged =
    initialChanged ||
    JSON.stringify(sortedSet(before.errorStates)) !== JSON.stringify(sortedSet(after.errorStates)) ||
    JSON.stringify(sortedSet(before.expectedActions)) !== JSON.stringify(sortedSet(after.expectedActions)) ||
    [addedStates, removedStates, changedStates, addedActions, removedActions, addedDeadEnds, resolvedDeadEnds, addedTransitions, removedTransitions].some(
      (changes) => changes.length > 0
    )
  return {
    addedStates,
    removedStates,
    changedStates,
    initialChanged,
    addedActions,
    removedActions,
    addedDeadEnds,
    resolvedDeadEnds,
    addedTransitions,
    removedTransitions,
    inconclusive,
    equivalent: !inconclusive && !declarationsChanged,
  }
}
