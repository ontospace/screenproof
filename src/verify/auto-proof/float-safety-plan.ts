// Find which inductive facts a source obligation can use. This only prunes
// proof search. Never remove a predecessor, edit a verdict, or introduce a
// fact. In particular every executable path is still checked for witnesses.
import type { TsNode, TsSourceFile } from "../ast-utils"
import type { FloatModel, Obligation } from "./float-model"
import { factsOf } from "./float-loop"
import { decideFloat } from "./float-solver"
import { TRUE } from "./float-terms"

type Goal = { blocked: boolean; loops: boolean; independent?: Obligation }
export const loopDemand = async (m: FloatModel, files: ReadonlyMap<TsSourceFile, string>) => {
  const goals = new Map<TsNode, Map<string, Goal>>()
  for (const o of m.obligations) {
    if (!o.unreachable || !files.has(o.node.getSourceFile())) continue
    const properties = goals.get(o.node) ?? new Map<string, Goal>()
    goals.set(o.node, properties)
    let goal = properties.get(o.property)
    if (!goal) {
      goal = { blocked: m.incompleteSites.has(o.node) || (o.property === "statement reachability" && m.entered.has(o.node)), loops: false }
      properties.set(o.property, goal)
    }
    // The unreachable verdict requires every predecessor. An incomplete
    // one already excludes that verdict, even with perfect invariants.
    if (o.why !== undefined || o.state.gaps.size) goal.blocked = true
    else if (o.state.loopFacts.length) goal.loops = true
    else goal.independent ??= o
  }
  // An exact entry path can already decide this goal independently of
  // any loop. Keep the other arm when the caller requests a two-arm audit.
  for (const [node, properties] of goals) {
    if (m.opts.signal?.aborted) break
    for (const goal of properties.values()) {
      const path = goal.independent
      if (goal.blocked || !goal.loops || !path) continue
      const requested = m.opts.explainBranches
      if (requested && path.branchGuard) {
        const sf = node.getSourceFile()
        const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf))
        if (requested === true || requested.has(files.get(sf) + ":" + (pos.line + 1))) continue
      }
      const guard = path.bad ?? TRUE
      const sat = await decideFloat(m.opts, path.code, factsOf(path.state, undefined, [guard]), guard, "universal")
      if (sat.status === "sat") goal.blocked = true
    }
  }
  return (o: Obligation): boolean => !o.callerOnly && files.has(o.node.getSourceFile()) && (!o.unreachable || !goals.get(o.node)?.get(o.property)?.blocked)
}
