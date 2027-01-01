import { computeDigest } from "../../../receipt"
import { concrete } from "../../react/values"
import { feedbackSite, type FeedbackStep } from "./feedback-trace"
import { runZ3Smt2 } from "../../smt"
import { ruleId, type DeepEvidence } from "./evidence"
import { tick, type FeedbackState } from "./feedback-schedule"
import { feedbackKey } from "./feedback-state"
import type { ReactTreeDeepOptions } from "./index"
import type { RootEnvironment } from "./runtime"

const CODE = "react-tree-ping-pong-divergence"

// Construct the reachable product of the rendered fibers, pending updates,
// effects and captured environments. A transition is a real commit. A terminal
// queue has no successor. Use the general path explorer for nonfinite values,
// nondeterministic decisions or any path whose feasibility needs extra facts.
export const finiteFeedback = async (root: RootEnvironment, initial: FeedbackState, options: ReactTreeDeepOptions, evidence: DeepEvidence): Promise<boolean> => {
  // Build a joint transition relation when multiple effects interact.
  // Also retain the finite-state check for string state machines.
  const slots = initial.tree.fibers.flatMap((fiber) => [...fiber.state.stateSlots.values()].map(concrete))
  if (!slots.length || (initial.effects.size < 2 && !slots.every((v) => v.kind === "literal" && typeof v.value === "string"))) return false
  const ids = new Map<string, number>()
  const edges: [number, number][] = []
  const trace: FeedbackStep[] = []
  let state = initial
  for (;;) {
    if (state.state.gaps.size || state.state.choices.size || state.state.deferred.length || [...state.state.resources.values()].some((r) => r.active) || options.signal?.aborted)
      return false
    const key = feedbackKey(state)
    const old = ids.get(key)
    const id = old ?? ids.size
    if (ids.size) edges.push([ids.size - 1, id])
    if (old !== undefined) break
    if (id >= 54) return false
    ids.set(key, id)
    const steps = await tick(root, state)
    const step = steps[0]
    if (steps.length !== 1 || step?.kind !== "done" || step.state.gaps.size || step.state.choices.size) return false
    if (!step.value.next) break
    const { next, ...transition } = step.value
    trace.push(transition)
    state = next
  }
  if (!edges.length) return false
  // An execution of |V| commits in a closed |V|-state transition system
  // exists exactly when there is a reachable cycle. Leave every intermediate
  // state to the solver and require all adjacent pairs to be legal.
  const relation = edges.map(([a, b]) => `(and (= s ${a}) (= t ${b}))`).join(" ")
  // Distinguish isomorphic graphs reached from different source programs
  // or composed roots in the same verifier cache.
  const files = root.rt.program.program
    .getSourceFiles()
    .filter((file) => !file.isDeclarationFile)
    .map((file) => [file.fileName, file.text])
  const digest = computeDigest(JSON.stringify([files, root.rt.component.node.pos, [...ids.keys()]]))
  const query = [
    `; React feedback product ${digest}`,
    "(set-logic QF_LIA)",
    `(define-fun step ((s Int) (t Int)) Bool (or ${relation}))`,
    "(declare-const q0 Int)",
    "(assert (= q0 0))",
  ]
  for (let i = 1; i <= ids.size; i++) {
    query.push(`(declare-const q${i} Int)`, `(assert (step q${i - 1} q${i}))`)
  }
  query.push("(check-sat)")
  const result = await runZ3Smt2(query.join("\n"), { ...options, logic: "QF_LIA", ruleId: ruleId(CODE) })
  if (!result.receipt) return false
  const { node, name } = root.rt.component
  if (result.status === "sat") {
    const last = edges.at(-1)![1]
    if (last >= trace.length) return false
    const steps = trace.map((step, i) => `Tick ${i + 1}: ${step.detail}`)
    const { location, path } = feedbackSite(state, trace.slice(last))
    evidence.violation(CODE, node, name, "smt-proved", {
      location,
      message: `A joint SCC cycle in ${path} causes a repeating React render/effect cycle.`,
      counterexample: steps.join(" -> "),
      witness: [`Tick 0: mount ${name}.`, ...steps, `The last commit returns to tick ${last}.`],
    })
  } else if (result.status === "unsat") {
    evidence.safe(
      CODE,
      node,
      name,
      "smt-proved",
      `The reachable ${ids.size}-state React product admits no execution of ${ids.size} commits. Every queue drains.`,
      "ping-pong-termination"
    )
  } else return false
  evidence.receipts.push(result.receipt)
  return true
}
