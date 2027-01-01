import type { CallExpression, Node } from "../../lang/ts"
import type { DataflowProgram } from "../ts-dataflow/program"
import { joinHtmlState, type HtmlState } from "./helpers"

/** Track dependencies on resolved declarations. The worklist collects only
 * callers whose input summaries grew, including recursive calls. */
export const returnSummaries = (program: DataflowProgram) => {
  const bodies = new Map<Node, () => Promise<HtmlState | undefined>>()
  const dependencies = new Map<Node, Set<Node>>()
  const result = new Map<Node, HtmlState>()
  const callees = new Map<CallExpression, Node | undefined>()
  let active: Node | undefined
  const read = async (call: CallExpression): Promise<HtmlState | undefined> => {
    if (!callees.has(call)) callees.set(call, await program.resolveCalleeDecl(call))
    const callee = callees.get(call)
    if (!callee || !bodies.has(callee)) return undefined
    if (active) {
      const callers = dependencies.get(callee) ?? new Set<Node>()
      dependencies.set(callee, callers.add(active))
    }
    return result.get(callee) ?? "pending"
  }
  const solve = async () => {
    const pending = new Set(bodies.keys())
    // A declaration can only increase through the finite set of return states.
    while (pending.size) {
      const key = pending.values().next().value!
      pending.delete(key)
      active = key
      const state = await bodies.get(key)!()
      active = undefined
      if (!state) continue
      const previous = result.get(key) ?? "pending"
      const next = joinHtmlState(previous, state)
      if (next === previous) continue
      result.set(key, next)
      for (const caller of dependencies.get(key) ?? []) pending.add(caller)
    }
  }
  return {
    read,
    solve,
    register: async (fn: Node, body: () => HtmlState | undefined | Promise<HtmlState | undefined>) => {
      bodies.set(fn, async () => await body())
    },
  }
}
