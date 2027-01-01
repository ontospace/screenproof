import type { LoopStudy } from "./float-loop"
import type { FlowState } from "./float-model"
import type { FpDecision } from "./float-solver"
import { all, constOf, not, term, TRUE, type Term } from "./float-terms"

type Query = (state: FlowState, goal: Term, assumptions: readonly Term[]) => Promise<FpDecision>

// Typed writes can change data while preserving the extent of storage.
// Propose this relation on the arbitrary loop head, including the
// storage seen through aliases. A call that changes its length must
// pass the same initiation and preservation checks as a direct write.
export const storageCandidates = (study: Pick<LoopStudy, "tracked">) =>
  study.tracked
    .filter((v) => v.typedStorage)
    .map((v) => {
      const invariant = (now: Term) => term("eq", v.initial, now)
      return {
        initial: invariant(v.initial),
        before: invariant(v.head),
        after: (s: FlowState) => {
          const next = v.get(s)
          return next === undefined ? undefined : invariant(next)
        },
      }
    })

// Prove a bounded, strictly increasing integer counter and the storage
// invariants simultaneously. This avoids rediscovering a separate fixed
// point for each component of a nested loop. Each query includes the
// actual branch guards and evaluates the lowered successor, so continue
// edges and writes through aliases participate in the same induction.
export const proveCounter = async (
  study: LoopStudy,
  storage: ReturnType<typeof storageCandidates>,
  query: Query
): Promise<{ label: string; evidence: FpDecision[] } | undefined> => {
  if (!study.step.back.length || !study.first.taken.length || study.step.exits.some((e) => e.state.gaps.size)) return
  if (study.step.back.some((s) => s.gaps.size)) return
  // Leave interacting scalar updates to the general invariant fixed point.
  const [counter, other] = study.tracked.filter((v) => v.field === "scalar" && v.head.sort === "Float64")
  if (!counter || other) return
  const start = constOf(counter.initial)
  if (typeof start !== "number" || !Number.isSafeInteger(start) || start < 0) return
  for (const back of study.step.back) {
    const next = counter.get(back)
    if (next?.kind !== "op" || next.op !== "plus" || !next.args.includes(counter.head)) return
  }
  const within = (v: Term) => all([term("safe", v), term("ge", v, counter.initial)])
  const initial = all([within(counter.initial), ...storage.map((p) => p.initial)])
  const base = await query(study.initial, not(initial), [])
  if (base.status !== "unsat") return
  let entered = false
  for (const state of study.first.taken) {
    if ((await query(state, TRUE, [])).status === "sat") {
      entered = true
      break
    }
  }
  if (!entered) return
  const invariants = [within(counter.head), ...storage.map((p) => p.before)]
  const evidence = [base]
  for (const back of study.step.back) {
    const after = counter.get(back)
    const post = storage.map((p) => p.after(back))
    if (!after || !post.every((t): t is Term => t !== undefined)) return
    const bad = not(all([within(after), term("gt", after, counter.head), ...post]))
    const check = await query(back, bad, invariants)
    if (check.status !== "unsat") return
    evidence.push(check)
  }
  study.facts.accepted = invariants
  study.facts.proved = true
  return { label: counter.label, evidence }
}
