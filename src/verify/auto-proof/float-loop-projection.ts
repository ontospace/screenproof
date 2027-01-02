// Keep the actual loop transition, independent of lexical activation
// lifetimes. Every concrete replayable edge still needs its controls,
// observable array views and record edits. Abstract edges need the SSA
// successors of all tracked locations, the heap ranking side condition
// and the full predecessor and domain facts.
import { rankingEdits } from "./float-heap"
import type { Term } from "./float-terms"
import type { LoopStudy } from "./float-loop"
import type { FlowState } from "./float-model"
import { snapshotObligation } from "./float-values"

// Construct this closure outside the projection. Its entire captured
// environment is the relation, with no pointer to an old activation.
const lookup = (values: ReadonlyMap<FlowState, Term | undefined>) => (end: FlowState) => values.get(end)

export const projectRanking = (study: LoopStudy): LoopStudy => {
  const controls = new Set(study.writes.control)
  // The later fixed point adds dependencies from tracked successors.
  for (const component of study.tracked) controls.add(component.id)

  const replay = new Set<FlowState>()
  const indexed = new Set<FlowState>()
  for (const { entry, iteration } of study.prefix)
    for (const back of iteration.back) {
      if (!back.concrete || back.gaps.size) continue
      replay.add(entry)
      replay.add(back)
      // A record-only transition needs its edits but has no indexed
      // storage to traverse. Include both states whenever comparison
      // can enter readIndexed, even through a chain of shared views.
      if (study.writes.readsContents)
        for (const id of study.writes.objects) {
          if (!entry.heap.get(id)?.length || !back.heap.get(id)?.length) continue
          indexed.add(entry)
          indexed.add(back)
          break
        }
    }
  const projected = new Map<FlowState, FlowState>()
  const state = (source: FlowState): FlowState => {
    const previous = projected.get(source)
    if (previous) return previous
    let next = snapshotObligation(source)
    const initial = source === study.initial
    const concrete = replay.has(source)
    // Recurrent-region seeds use entry-order numeric inputs, including
    // those outside the control slice. Persist the whole ordered list.
    const inputs = initial && source.concrete && study.first.taken.length && study.step.back.length
    if (inputs) {
      for (const [key, slot] of source.cells.raw.snapshot()) {
        if ((concrete && controls.has(key)) || (slot.kind === "number" && slot.scalar.kind === "symbol" && slot.scalar.input)) next.cells.set(key, source.cells.get(key)!)
      }
    } else if (concrete) {
      for (const key of controls) {
        const item = source.cells.get(key)
        if (item) next.cells.set(key, item)
      }
    }
    if (indexed.has(source)) {
      // Reads can materialize unseen slots and emit domain constraints.
      // Share the same heap and domain history for every such comparison.
      next = { ...next, edits: source.edits, heap: source.heap, domains: source.domains }
    } else if (concrete) {
      next = { ...next, edits: source.edits }
      const keep = (id: number) => {
        const store = source.heap.get(id)
        if (store) next.heap.set(id, store)
      }
      for (const id of study.writes.objects) keep(id)
      for (const item of next.cells.values()) if (item.kind === "ref") keep(item.id)
    }
    projected.set(source, next)
    return next
  }
  const iteration = (it: LoopStudy["first"]) => ({
    taken: it.taken.map(state),
    back: it.back.map(state),
    exits: it.exits.map((exit) => ({ ...exit, state: state(exit.state) })),
  })
  const step = iteration(study.step)
  const prefix = study.prefix.map((p) => ({ entry: state(p.entry), iteration: iteration(p.iteration) }))
  return {
    ...study,
    initial: state(study.initial),
    head: state(study.head),
    first: prefix[0]?.iteration ?? iteration(study.first),
    prefix,
    step,
    rankingEdits: study.step.back.map((end) => rankingEdits(study.head, end)),
    tracked: study.tracked.map((component) => {
      const successors = new Map(step.back.map((back, i) => [back, component.get(study.step.back[i]!)]))
      return { ...component, get: lookup(successors) }
    }),
  }
}
