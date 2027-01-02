// The cursor abstraction is a proof only after checking the initial
// domain and every actual assignment in IEEE arithmetic.
import type { TsNode } from "../ast-utils"
import { cursorPrograms, type CursorProgram } from "./float-cursor-ir"
import { cursorTransfer } from "./float-cursor-state"
import type { FloatModel } from "./float-model"
import type { RecGroup } from "./float-program"
import { decideFloat, type FpDecision } from "./float-solver"
import type { TerminationResult } from "./float-termination"
import { all, literal, not, term, TRUE, ZERO, type Term } from "./float-terms"

const rank = async (m: FloatModel, group: RecGroup, program: CursorProgram): Promise<TerminationResult[] | undefined> => {
  const proof = cursorTransfer(program, group, m.opts.signal)
  if (!proof) return
  const evidence: FpDecision[] = []
  const length = m.fresh(program.str + ".length", "Float64", false)
  const index = m.fresh(program.index, "Float64", false)
  const bounded = (i: Term) => all([term("safe", i), term("ge", i, ZERO), term("le", i, length)])
  const lengthFacts = [term("safe", length), term("ge", length, ZERO)]
  const check = async (facts: Term[], obligation: Term) => {
    const rule = "ts/non-termination"
    const possible = await decideFloat(m.opts, rule, facts, TRUE, "universal")
    if (possible.status !== "sat") return false
    const violation = await decideFloat(m.opts, rule, facts, not(obligation), "universal")
    if (violation.status !== "unsat") return false
    evidence.push(violation)
    return true
  }
  if (!(await check(lengthFacts, all(program.initial.map((n) => bounded(literal(n))))))) return
  for (const [amount, ends] of proof.steps)
    for (const end of ends) {
      const next = term("plus", index, literal(amount))
      if (!(await check([...lengthFacts, bounded(index), term(end ? "eq" : "lt", index, length)], all([bounded(next), term("gt", next, index)])))) return
    }
  const result = (node: TsNode, what: string): TerminationResult => ({
    node,
    verdict: "proved",
    evidence: evidence[0],
    supportingEvidence: evidence.slice(1),
    description: what + ". The private " + program.index + " offset stays in [0, " + program.str + ".length]. Assumes standard strings without inherited numeric keys",
  })
  return [
    ...group.functions.map((fn) => result(fn, "All recursive cycles strictly decrease remaining UTF-16 units. Non-consuming calls descend an acyclic order")),
    ...group.calls.map((c) =>
      result(
        c.call,
        proof.calls.get(c.call)
          ? "Every path to this recursive call consumes at least one UTF-16 unit"
          : "This call cannot restore consumed input and descends the call rank from " + proof.rank.get(c.from) + " to " + proof.rank.get(c.to)
      )
    ),
    ...[...proof.loops].map((loop) => result(loop, "All continuing paths consume at least one UTF-16 unit")),
  ]
}

export const cursorRankings = async (m: FloatModel, groups: readonly RecGroup[], results: readonly TerminationResult[]) => {
  const open = new Set(results.filter((r) => r.verdict === "inconclusive").map((r) => r.node))
  const failed = new Set(results.filter((r) => r.verdict === "refuted").map((r) => r.node))
  const extra = new Map<TsNode, TerminationResult>()
  for (const group of groups) {
    if (m.opts.signal?.aborted || !group.functions.some((f) => open.has(f)) || group.functions.some((f) => failed.has(f))) continue
    for (const p of await cursorPrograms(m, group)) {
      const proven = await rank(m, group, p)
      if (!proven || proven.some((r) => failed.has(r.node))) continue
      for (const r of proven) extra.set(r.node, r)
      break
    }
  }
  if (!extra.size) return results
  return [...results.filter((r) => r.verdict !== "inconclusive" || !extra.has(r.node)), ...extra.values()]
}
