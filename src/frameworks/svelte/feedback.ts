import { computeDigest } from "../../receipt"
import { all, any, constOf, encodeTerms } from "../../verify/auto-proof/float-terms"
import { runZ3Smt2 } from "../../verify/smt"
import type { CycleDecision, ReactiveCycleSite } from "../../verify/symbolic-reactive-cycle"
import { reactiveFootprint } from "../../verify/symbolic-reactive-effects"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import { optZ3Fields } from "../compose-helpers"
import type { SvelteComposeOptions } from "./compose"
import type { SvelteObligation } from "./extract"
import { feedbackGraph, type FeedbackGraph } from "./feedback-flow"
import { replayFeedback } from "./feedback-replay"

type Projection = FeedbackGraph & { readonly replay?: CycleDecision }
const projections = new WeakMap<SvelteObligation, Projection>()
export const projectFeedback = async (program: ReactiveProgram, site: ReactiveCycleSite, dom: ReadonlyMap<string, string>): Promise<Projection | undefined> => {
  if (site.decision.status === "refuted" || site.callback.kind !== "effect" || site.callback.fn.params.length || site.componentSize !== 1) return
  const access = reactiveFootprint(program, site.callback.fn)
  if (!access.heapMutation && !(site.decision.status === "unknown" && [...access.writes].some((id) => access.reads.has(id)))) return
  // A two-run certificate applies to an isolated callback only. A sibling
  // writer can change its guard before the next run.
  for (const other of program.callbacks)
    if (other !== site.callback && other.kind !== "derived") {
      const writes = reactiveFootprint(program, other.fn).writes
      if ([...access.reads].some((id) => writes.has(id))) return
    }
  const graph = await feedbackGraph(program, site.callback.fn, dom)
  if (![...access.reads].some((id) => dom.has(id)) && (graph.incomplete.length || graph.pairs.some((pair) => constOf(pair) !== false))) {
    const replay = await replayFeedback(program, site.callback.fn, access)
    if (replay) return { ...graph, replay }
  }
  return graph
}
export const attachFeedback = (ob: SvelteObligation, graph: Projection) => projections.set(ob, graph)

const open = (detail: string): CycleDecision => ({ status: "unknown", level: "unverified", detail })
export const decideFeedback = async (ob: SvelteObligation, opts: SvelteComposeOptions): Promise<CycleDecision | undefined> => {
  const graph = projections.get(ob)
  if (!graph) return
  if (opts.signal?.aborted) return open("Verification was interrupted.")
  if (graph.replay) return graph.replay
  const { stores, incomplete, pairs, paths, resumed } = graph
  if (!stores.length) return open(incomplete[0]?.reason ?? "No reachable local state store was established.")
  const targets = [...new Set(stores.map((e) => e.name))].join(", ")
  const hostOnly = stores.every((s) => s.host !== undefined) && !pairs.length
  const hostDetail = `Across ${paths} synchronous paths, writes to ${targets} update native DOM storage. No store can notify the bound element reference.`
  if (!incomplete.length && hostOnly) {
    return { status: "proved", level: "model-checked", detail: hostDetail }
  }
  // Include incomplete paths in the violation relation. A SAT answer can
  // describe an abstract input rather than an executable counterexample.
  const bad = any([...pairs, ...incomplete.map((i) => all(i.guards))])
  const detail = hostOnly
    ? hostDetail
    : `For every initial local state and fixed typed inputs, a synchronous update through ${targets} cannot trigger another local update on the next run. Checked ${paths} first-run paths and ${pairs.length} successor paths within one flush.` +
      (resumed ? " Writes after suspension run in a later turn." : "")
  if (constOf(bad) === false) return { status: "proved", level: "model-checked", detail }
  if (opts.skipSmt) return open("SMT was skipped for synchronous feedback.")
  const encoded = encodeTerms([], bad)
  const script = encoded.script(undefined, false)
  const result = await runZ3Smt2(script, { ...optZ3Fields(opts), ruleId: ob.ruleId, logic: encoded.logic })
  if (result.status === "unsat" && !encoded.refuteOnly)
    return { status: "proved", level: "smt-proved", detail: `${detail} Z3 checked ${encoded.logic} obligation ${computeDigest(script)}.` }
  return open(result.reason ?? incomplete[0]?.reason ?? "A repeated synchronous notification was not excluded by the projected dependencies.")
}
