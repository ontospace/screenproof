import type { FlowState } from "./float-model"
import { CellStore } from "./float-cells"
import { FlowHeap } from "./float-heap-store"
import { DomainHistory } from "./float-domain-history"
import { constOf, type Term } from "./float-terms"
export const emptyFlow = (): FlowState => ({
  edits: [],
  cells: new CellStore(),
  heap: new FlowHeap(),
  facts: [],
  domains: new DomainHistory(),
  notes: [],
  gaps: new Set(),
  loopFacts: [],
  escapedFns: new Set(),
  escapedRefs: new Set(),
  effects: 0,
  concrete: true,
  catchDepth: 0,
})
export const cloneFlow = (s: FlowState): FlowState => ({
  ...(s.jobs ? { jobs: s.jobs } : {}),
  ...(s.unresolvedImports ? { unresolvedImports: s.unresolvedImports } : {}),
  ...(s.startupProjection ? { startupProjection: s.startupProjection } : {}),
  edits: [...s.edits],
  cells: s.cells.fork(),
  heap: s.heap.fork(),
  facts: [...s.facts],
  domains: s.domains.fork(),
  notes: [...s.notes],
  gaps: new Set(s.gaps),
  loopFacts: [...s.loopFacts],
  escapedFns: s.escapedFns,
  escapedRefs: s.escapedRefs,
  effects: s.effects,
  concrete: s.concrete,
  catchDepth: s.catchDepth,
})
export const fork = (s: FlowState, when: Term): FlowState => {
  const child = cloneFlow(s)
  if (constOf(when) !== true) child.facts.push(when)
  return child
}
