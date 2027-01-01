import { ClassHistory, replayableExit } from "./float-class-history"
import { opaqueEffects } from "./float-effects"
import { markClassMissing } from "./float-class-entries"
import { cloneFlow, symbolCell, value, type FloatModel, type FlowState } from "./float-model"
import type { StatementHost } from "./float-stmt"
import type { TsNode } from "../ast-utils"

const sharedBindings = (m: FloatModel, s: FlowState, classes: readonly TsNode[]): Set<string> => {
  const visited = new Set<TsNode>()
  const bindings = new Set<string>()
  const scan = (n: TsNode) => {
    if (visited.has(n) || m.ts.isTypeNode(n)) return
    visited.add(n)
    if (m.ts.isIdentifier(n)) {
      const id = symbolCell(m, n)
      const item = id !== undefined ? s.cells.get(id) : undefined
      if (id !== undefined && item) bindings.add(id)
      if (item?.kind === "fn" && item.fn.body) scan(item.fn.body)
    }
    m.ts.forEachChild(n, scan)
  }
  for (const type of classes) scan(type)
  return bindings
}

/** Module-level singleton classes can be shared by unrelated public calls.
 * Replaying one proven write and closing later transfers gives both a
 * witnessable prefix and coverage for arbitrarily many calls. */
type Entries = (s: FlowState, history?: ClassHistory, collect?: (exit: FlowState) => void) => void
export const classModuleHistory = (host: StatementHost, module: FlowState, projected: boolean, entries: Entries) => {
  const { model: m } = host
  const known = [...module.heap].filter(([, o]) => o.classObject !== undefined)
  const root = known[0]?.[0]
  if (root === undefined) {
    entries(cloneFlow(module))
    return
  }
  const bindings = sharedBindings(
    m,
    module,
    known.map(([, store]) => store.classObject!.definition.node)
  )
  const history = new ClassHistory(module, value({ kind: "ref", id: root }) as Extract<ReturnType<typeof value>, { kind: "ref" }>, bindings)
  // Disjoint module cells do not imply disjoint environments. Calls to
  // foreign code can still invoke retained callbacks and modify objects
  // that escaped at startup or in an earlier entry. Include the abstract
  // interference step in the fixed point, never in the witness prefix.
  const environment = (source: FlowState) => {
    if (!(source.escapedRefs.size || source.escapedFns.size || (projected && source.heap.externalIds().size))) return
    const transition = cloneFlow(source)
    transition.concrete = false
    opaqueEffects(m, transition, "another module's external call", [], false, false)
    history.transfer(source, transition)
  }
  const transfer = (source: FlowState, next: FlowState) => {
    history.transfer(source, next)
    if (next.escapedRefs !== source.escapedRefs || next.escapedFns !== source.escapedFns) environment(next)
  }
  environment(module)
  // Transfer joins into the next abstract head. It never changes the
  // current head, so an exit can join as soon as its entry completes.
  // Keep exactly the same concrete prefixes in traversal order.
  const replay: FlowState[] = []
  entries(cloneFlow(module), history, (exit) => {
    transfer(module, exit)
    if (replay.length < 4 && replayableExit(module, exit) && history.differs(module, exit)) replay.push(exit)
  })
  const discarded = () => m.opts.signal?.aborted || (m.exhausted && !m.compactPaths)
  for (const state of replay) {
    if (discarded()) return
    entries(cloneFlow(state), history, (next) => transfer(state, next))
  }
  if (!history.widened) return
  for (let i = 0; i < 4; i++) {
    if (discarded()) return
    const revision = history.revision
    for (const head of history.heads(m)) {
      if (discarded()) return
      environment(head)
      entries(head, history, (next) => transfer(head, next))
    }
    if (revision === history.revision) return
  }
  for (const [, store] of known)
    if (store.classObject?.role === "constructor") markClassMissing(host, module, store.classObject.definition, "module class heap did not converge within four widening passes")
}
