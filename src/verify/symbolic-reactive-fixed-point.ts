import { not, literal } from "./auto-proof/float-terms"
import { copyPath, type Flow } from "./symbolic-reactive-path-state"
import { createPathModel, initializePath, invokePath } from "./symbolic-reactive-paths"
import { compareIdentity } from "./symbolic-reactive-path-values"
import type { ReactiveCallback, ReactiveProgram } from "./symbolic-reactive-program"

export interface SingleCallbackFixedPoint {
  readonly program: ReactiveProgram
  readonly callback: ReactiveCallback
  readonly observable: ReadonlySet<string>
}

/** Project two executions of the original callback in the same state space.
 * A proof that the second execution cannot notify a tracked cell establishes
 * quiescence for an isolated callback, including NaN and both zero signs.
 */
export const fixedPointPaths = (check: SingleCallbackFixedPoint) => {
  const { callback, program } = check
  const model = createPathModel(program)
  const initial = initializePath(model)
  const first = invokePath(model, initial, callback.fn, [])
  const paths: Flow[] = []
  const violations: { facts: Flow["state"]["facts"]; message: string }[] = []
  const incomplete: typeof violations = []
  for (const from of first) {
    if (from.completion !== undefined || from.state.suspended) {
      incomplete.push({ facts: from.state.facts, message: "The first callback can exit through an opaque or asynchronous path." })
      continue
    }
    const eventOffset = from.state.events.length
    for (const to of invokePath(model, copyPath(from.state), callback.fn, [])) {
      paths.push(to)
      if (to.completion !== undefined || to.state.suspended)
        incomplete.push({ facts: to.state.facts, message: "The next callback can exit through an opaque or asynchronous path." })
      for (const reason of to.state.unknown) incomplete.push({ facts: to.state.facts, message: reason })
      for (const event of to.state.events.slice(eventOffset)) {
        if (event.kind !== "write" || !check.observable.has(event.target)) continue
        const cell = program.cells.get(event.target)
        if (cell === undefined) continue
        const same = cell.mode === "always" ? literal(false) : compareIdentity(event.previous, event.value, cell.mode === "strict")
        if (same === undefined) incomplete.push({ facts: to.state.facts, message: "The next update has an unknown equality outcome." })
        else violations.push({ facts: [...to.state.facts, not(same)], message: `A second execution can still change "${cell.subject}".` })
      }
    }
  }
  return { paths, violations, incomplete }
}
