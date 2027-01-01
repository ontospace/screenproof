import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../../../receipt"
import { dispatchReactEvent, eventKeys } from "../../react/event-dispatch"
import { ReactExplorationLimit, type RunState } from "../../react/model"
import { ruleId } from "./evidence"
import { runEffects, tick, type FeedbackState } from "./feedback-schedule"
import { snapshotFeedback } from "./feedback-state"
import type { ReactTreeDeepOptions } from "./index"
import { buildPath, type RootEnvironment, type TreePath } from "./runtime"

export type CommitEdge = {
  readonly tree: TreePath
  readonly next: TreePath
  readonly action: string
  readonly witness: readonly string[]
}

export interface InductionProof {
  readonly predicate: string
  readonly certs: readonly EngineReceipt[]
  readonly steps: number
}

interface Observer {
  readonly close?: (mounted: FeedbackState, events: typeof dispatches) => Promise<InductionProof | undefined>
  readonly code: string
  readonly onCommit: (edge: CommitEdge) => Promise<void>
  readonly onVisit?: (tree: TreePath) => void
  readonly incomplete: (reason: string) => void
}

interface Trace {
  readonly depth: number
  readonly event: string
  readonly committed: boolean
  readonly prior?: Trace
}
interface Node {
  readonly id: number
  readonly mounted: FeedbackState
  readonly trace: Trace | undefined
}

const description = (trace: Trace) => {
  const parts = [trace.event]
  for (let x = trace.prior; x; x = x.prior) parts.push(x.event + (x.committed ? " -> commit -> " : " -> "))
  return parts.reverse().join("")
}

const steps = (trace?: Trace) => {
  const result: string[] = []
  for (let x = trace; x; x = x.prior) result.push(x.event)
  return result.reverse()
}

const issue = (before: RunState, after: RunState) => {
  if (after.pathLimitReached) return "An event or render exceeded the path budget."
  for (const [id, g] of after.gaps) if (!before.gaps.has(id) && (!g.rule || g.opaqueCall)) return g.reason
}

export const dispatches = async function* (mounted: FeedbackState) {
  for (const host of mounted.tree.hosts) {
    if (host.hidden) continue
    for (const key of eventKeys(host.eventPath)) {
      const id = host.node.props.get("id")
      const target = id?.kind === "literal" && typeof id.value === "string" ? " (#" + id.value + ")" : ""
      for (const event of await dispatchReactEvent(mounted.state, host.eventPath, key)) {
        const trace = event.state.dispatchTrace
        const detail = trace && trace.length > 1 ? trace.join(" -> ") : key
        yield { event, label: detail + target, target: host.id }
      }
    }
  }
}

/** Explore the committed-state transition relation. A node settles all
 * scheduled updates before enabling the next host dispatch. The worklist
 * folds equal reachable stores, never a repetition of listener names. */
export const visitUpdates = async (origin: RootEnvironment, tree: TreePath, opts: ReactTreeDeepOptions, observer: Observer) => {
  const { onCommit, onVisit, incomplete } = observer
  const seen = new Map<string, number>()
  const queue: Node[] = []
  const states: string[] = []
  const lemmas: [number, InductionProof][] = []
  const edges: [number, number, string, string][] = []
  let events = 0,
    commits = 0,
    longest = 0,
    closed = true
  const fail = (reason: string) => {
    closed = false
    incomplete(reason)
  }
  const register = (raw: FeedbackState, trace: Trace | undefined): number => {
    // A suspended callback carries a continuation, including captures that
    // do not have JS object identities. Explore it, but never equate it with
    // another continuation simply because both originated on the same line.
    const { key, input } = snapshotFeedback(raw, true)
    const canFold = !input.state.deferred.length
    const known = canFold ? seen.get(key) : undefined
    if (known !== undefined) return known
    if (opts.maxEventStates !== undefined && states.length >= opts.maxEventStates)
      throw new ReactExplorationLimit("maxEventStates=" + opts.maxEventStates + " left an unexplored event frontier.")
    const id = states.length
    states.push(computeDigest(key))
    if (canFold) seen.set(key, id)
    queue.push({ id, mounted: input, trace })
    onVisit?.(input.tree)
    return id
  }
  const advance = async (node: Node, start: FeedbackState, action?: string, target = "") => {
    const before = node.mounted
    const ready: FeedbackState[] = []
    for (const result of await tick(origin, start)) {
      if (result.kind !== "done") {
        fail("The scheduled state update did not complete.")
        continue
      }
      const next = result.value.next
      const after = next ?? { ...start, state: result.state }
      const problem = issue(before.state, after.state) ?? issue(before.tree.state, after.tree.state)
      if (problem) {
        fail(problem)
        continue
      }
      if (!next && action === undefined) {
        // Keep the guard under which every external store agreed. Other
        // branches can still require a synchronous render before dispatch.
        ready.push(after)
        continue
      }
      const trace: Trace = {
        depth: (node.trace?.depth ?? 0) + 1,
        event: action ?? (result.value.resumed ? result.value.detail : "effect update"),
        committed: after.tree !== before.tree,
        ...(node.trace ? { prior: node.trace } : {}),
      }
      longest = Math.max(longest, trace.depth)
      if (after.tree !== before.tree) {
        commits++
        await onCommit({ tree: before.tree, next: after.tree, action: description(trace), witness: steps(trace) })
      }
      const to = register(after, trace)
      edges.push([node.id, to, target, trace.event])
    }
    return ready
  }
  try {
    onVisit?.(tree)
    for (const update of await buildPath(origin, tree, true)) {
      if (update.kind !== "done") {
        fail("A prop update did not yield a committed tree.")
        continue
      }
      const problem = issue(tree.state, update.state)
      if (problem) {
        fail(problem)
        continue
      }
      const next = { ...tree, ...update.value, state: update.state }
      await onCommit({ tree, next, action: "render again", witness: ["render again"] })
    }
    for (const setup of await runEffects(tree, new Map())) {
      if (setup.kind !== "done") {
        fail("A mounted effect did not complete.")
        continue
      }
      const problem = issue(tree.state, setup.state)
      if (problem) {
        fail(problem)
        continue
      }
      register(setup.value, undefined)
    }
    while (queue.length) {
      if (opts.signal?.aborted) throw new ReactExplorationLimit("Event exploration was cancelled.")
      const node = queue.shift()!
      for (const ready of await advance(node, node.mounted)) {
        const depth = node.trace?.depth ?? 0
        // Abstract acceleration is optional. Verify each candidate before
        // folding it, and continue with the exact successor relation on failure.
        if (observer.close && (depth === 1 || (depth >= 4 && Number.isInteger(Math.log2(depth))))) {
          const proof = await observer.close(ready, dispatches)
          if (proof) {
            lemmas.push([node.id, proof])
            continue
          }
        }
        for await (const { event, label, target } of dispatches(ready)) {
          if (event.kind !== "done") {
            fail("The event did not settle before the next render.")
            continue
          }
          const problem = issue(ready.state, event.state)
          if (problem) {
            fail(problem)
            continue
          }
          events++
          await advance(node, { ...ready, state: event.state }, label, target)
        }
      }
    }
  } catch (error) {
    if (!(error instanceof ReactExplorationLimit)) throw error
    fail(error.message + " Explored " + states.length + " states and " + events + " dispatches. The longest explored trace had " + longest + " steps.")
  }
  if (!closed || !states.length) return
  const id = ruleId(observer.code)
  const summary =
    "The host-event graph closed after " +
    states.length +
    " distinct states, " +
    events +
    " dispatches and " +
    commits +
    " commits. " +
    (lemmas.length ? "Induction proved closure for " + [...new Set(lemmas.map(([, proof]) => proof.predicate))].join(", ") + ". " : "") +
    "All finite sequences of settled host events in this model are covered from this mount."
  const receipt = mintEngineReceipt({
    ruleId: id,
    engine: "model-checker",
    status: "checked",
    queryDigest: computeDigest(JSON.stringify([id, states, edges, lemmas])),
    assertionCount: states.length + edges.length + lemmas.reduce((n, [, proof]) => n + proof.steps, 0),
  })
  return { summary, receipt, certs: lemmas.flatMap(([, proof]) => proof.certs) }
}
