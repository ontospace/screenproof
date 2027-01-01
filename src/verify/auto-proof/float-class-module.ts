import { forEachChildAsync } from "../../lang/ts/async"
import { ClassHistory } from "./float-class-history"
import { markClassMissing } from "./float-class-entries"
import { cloneFlow, symbolCell, value, type FloatModel, type Flow, type FlowState } from "./float-model"
import type { StatementHost } from "./float-stmt"
import type { TsNode } from "../ast-utils"

const sharedBindings = async (m: FloatModel, s: FlowState, classes: readonly TsNode[]): Promise<Set<string>> => {
  const visited = new Set<TsNode>()
  const bindings = new Set<string>()
  const scan = async (n: TsNode) => {
    if (visited.has(n) || m.ts.isTypeNode(n)) return
    visited.add(n)
    if (m.ts.isIdentifier(n)) {
      const id = await symbolCell(m, n)
      const item = id !== undefined ? s.cells.get(id) : undefined
      if (id !== undefined && item) bindings.add(id)
      if (item?.kind === "fn" && item.fn.body) await scan(item.fn.body)
    }
    await forEachChildAsync(n, scan)
  }
  for (const type of classes) await scan(type)
  return bindings
}

/** Module-level singleton classes can be shared by unrelated public calls.
 * Replaying one proven write and closing later transfers gives both a
 * witnessable prefix and coverage for arbitrarily many calls. */
export const classModuleHistory = async (host: StatementHost, module: FlowState, entries: (s: FlowState, history?: ClassHistory) => readonly Flow[] | Promise<readonly Flow[]>) => {
  const { model: m } = host
  const known = [...module.heap].filter(([, o]) => o.classObject !== undefined)
  const root = known[0]?.[0]
  if (root === undefined) {
    await entries(cloneFlow(module))
    return
  }
  const bindings = await sharedBindings(
    m,
    module,
    known.map(([, store]) => store.classObject!.definition.node)
  )
  const history = await ClassHistory.create(module, value({ kind: "ref", id: root }) as Extract<ReturnType<typeof value>, { kind: "ref" }>, bindings)
  const initial = await entries(cloneFlow(module), history)
  let replayed = 0
  for (const path of initial) {
    history.transfer(module, path.state)
    if (replayed >= 4 || !path.state.concrete || path.state.gaps.size > 0 || !history.differs(module, path.state)) continue
    replayed++
    for (const next of await entries(cloneFlow(path.state), history)) history.transfer(path.state, next.state)
  }
  if (!history.widened) return
  for (let i = 0; i < 4; i++) {
    if (m.opts.signal?.aborted) return
    const revision = history.revision
    for (const head of history.heads(m)) for (const path of await entries(head, history)) history.transfer(head, path.state)
    if (revision === history.revision) return
  }
  for (const [, store] of known)
    if (store.classObject?.role === "constructor") markClassMissing(host, module, store.classObject.definition, "module class heap did not converge within four widening passes")
}
