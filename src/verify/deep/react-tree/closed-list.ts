import { knownArray } from "../../react/bindings"
import { api, describeValue, fork, literal, type ListTrial, type Value } from "../../react/model"
import { atomLeaves, calc, choose, concrete, knownSame, valueKey } from "../../react/values"
import { type DeepEvidence, withInputs } from "./evidence"
import { visitUpdates } from "./event-graph"
import { proveEventInduction } from "./event-induction"
import type { TsNode } from "../../ast-utils"
import { sameLineage, sameKey } from "./react-keys"
import type { SiblingSlot } from "./reconcile-children"
import { ProjectionValues } from "./projection-values"
import type { ReactTreeDeepOptions } from "./index"
import type { Fiber, RootEnvironment, TreePath } from "./runtime"

const INDEX = "react-index-key-stateful-list"
type List = Extract<Value, { kind: "list" }>
const sources = (fiber: Fiber) => {
  const groups = new Map<string, List[]>()
  const pending = [fiber.view.output]
  const visited = new Set<Value>()
  while (pending.length) {
    const value = concrete(pending.pop()!)
    if (visited.has(value)) continue
    visited.add(value)
    if (value.kind === "list" && value.materialized && value.trials.length) {
      const lists = groups.get(value.site) ?? []
      lists.push(value)
      groups.set(value.site, lists)
    }
    const children = value.kind === "jsx" ? value.children : knownArray(fiber.state, value)
    for (const child of children ?? []) pending.push(child)
  }
  return groups
}

const unique = (list: List, item: Value): ListTrial | undefined => {
  const occurrences = list.trials.filter((row) => knownSame(item, row.item) === true)
  if (occurrences.length !== 1 || list.trials.some((row) => knownSame(item, row.item) === undefined)) return
  return occurrences[0]
}

const locate = (path: TreePath, row: ListTrial) => {
  const node = concrete(row.output)
  const slots = path.siblings.filter((slot) => slot.node === node)
  return slots.length === 1 ? slots[0] : undefined
}

const stateful = (path: TreePath, slot: SiblingSlot) => {
  const here = (id: string) => id === slot.id || id.startsWith(slot.id + "/")
  return (
    path.fibers.some((f) => here(f.id) && (f.state.stateSlots.size || f.state.refSlots.size)) ||
    path.hosts.some((h) => here(h.id) && ["input", "textarea", "select"].includes(h.node.tag))
  )
}

const typeOf = (slot: SiblingSlot) => slot.node.type ?? (slot.node.tag === "Fragment" ? api("react:Fragment") : undefined)

const verifyMove = async (tree: TreePath, next: TreePath, fiber: Fiber, from: SiblingSlot, to: SiblingSlot, action: string, e: DeepEvidence, opts: ReactTreeDeepOptions) => {
  if (!stateful(tree, from) && !stateful(next, to)) return
  const oldType = typeOf(from),
    newType = typeOf(to)
  const open = (why: string) => e.incomplete(INDEX, from.node.node, fiber.rt.component.name, why)
  if (!oldType || !newType || oldType.kind === "atom" || newType.kind === "atom") return open("A moved row has no resolved React element type.")
  const parents = from.parent === to.parent ? sameLineage(from.ancestors, to.ancestors) : literal(false)
  const a = from.key,
    b = to.key
  if ([a, b].some((key) => atomLeaves(key).some((v) => v.intrinsic !== undefined))) return open("A moved row depends on an environmental key.")
  const describe = (slot: SiblingSlot) => (slot.keyed ? "key " + describeValue(slot.key) : "implicit index " + slot.position)
  const changed = (inputs: string) => ({
    message: "An item moves to another position and loses its React state identity.",
    counterexample: withInputs(
      "Same item at position " + from.position + " with " + describe(from) + " -> " + action + " -> position " + to.position + " with " + describe(to) + ".",
      inputs
    ),
  })
  const siblings = tree.siblings.filter((slot) => slot.parent === from.parent)
  const incoming = next.siblings.filter((slot) => slot.parent === to.parent)
  for (const path of choose(fork(next.state), parents)) {
    if (path.kind !== "done") return open("The old sibling set could not be resolved.")
    const retain = path.value && valueKey(oldType) === valueKey(newType)
    const detail = retain
      ? "A stateful row keeps its identity moving from position " + from.position + " to " + to.position + " after " + action + "."
      : "A changed parent or element type separates the moved row from its prior state after " + action + "."
    if ([...siblings, ...incoming].some((s) => s.key.kind !== "literal")) {
      if (!retain) return open("A remount has symbolic sibling keys.")
      const same = from.keyed === to.keyed ? sameKey(a, b) : literal(false)
      await e.obligation(fiber.rt, opts, INDEX, from.node.node, path.state, calc("!", same), detail, changed)
      continue
    }
    if ([siblings, incoming].some((items) => new Set(items.map((s) => valueKey(s.key))).size !== items.length))
      return open("Duplicate keys prevent a unique association with the previous row.")
    const names = new ProjectionValues()
    const child = (s: SiblingSlot, generation: string) => {
      const type = typeOf(s)
      if (!type || type.kind === "atom") return
      return "Child(" + names.token(s.key) + ", " + names.token(type) + ", " + names.id(generation + s.id) + ")"
    }
    // Pass all previous siblings to the kernel. A change of ancestor
    // removes this sibling set from the lookup domain.
    const previous = path.value ? siblings.map((s) => child(s, "old:")) : []
    if (previous.includes(undefined)) return open("A sibling's element type is unresolved.")
    const target = child(to, "new:")
    const stateId = names.id("old:" + from.id)
    const projection = "ReconcileChild([" + previous.join(", ") + "], " + target + ").stateId " + (retain ? "==" : "!=") + " " + stateId
    await e.project(fiber.rt, opts, INDEX, from.node.node, path.state, "react/ReconcileHydration", projection, detail, changed)
  }
}

/** Follow real prop, effect and event updates. A fixed local literal does
 * not become a sortable list merely because Array.map supplied an index. */
export const checkClosedMoves = async (origin: RootEnvironment, tree: TreePath, e: DeepEvidence, opts: ReactTreeDeepOptions) => {
  const groupsOf = (path: TreePath) =>
    path.fibers.flatMap((fiber) => {
      const lists = sources(fiber)
      return lists.size ? [{ fiber, lists }] : []
    })
  const fields = new Map<TsNode, string>()
  const problems = new Set<string>()
  // A list can first appear after a sequence of host events. Skip its
  // successors only when the induction proves that none can materialize.
  const empty = (path: TreePath) => (groupsOf(path).length ? new Map<string, Value>() : new Map([["no list", literal(true)]]))
  const graph = await visitUpdates(origin, tree, opts, {
    code: INDEX,
    close: async (mounted, events) => proveEventInduction(origin, mounted, opts, INDEX, events, empty),
    onVisit(path) {
      for (const { fiber, lists } of groupsOf(path))
        for (const group of lists.values())
          for (const list of group) for (const row of list.trials) if (row.output.kind === "jsx") fields.set(row.output.node, fiber.rt.component.name)
    },
    onCommit: async ({ tree: previous, next, action }) => {
      for (const { fiber, lists } of groupsOf(previous)) {
        const current = next.fibers.find((f) => f.id === fiber.id && f.reused)
        if (!current) continue
        const after = sources(current)
        for (const [site, before] of lists) {
          const updated = after.get(site)
          if (before.length !== 1 || updated?.length !== 1) continue
          for (const row of before[0]!.trials) {
            const moved = unique(updated[0]!, row.item)
            if (!moved || !unique(before[0]!, row.item) || knownSame(row.index, moved.index) !== false) continue
            if (row.output.kind !== "jsx" || moved.output.kind !== "jsx") continue
            const from = locate(previous, row),
              to = locate(next, moved)
            if (!from || !to) {
              e.incomplete(INDEX, row.output.node, fiber.rt.component.name, "The moved element has no unique occurrence in a mounted sibling set.")
              continue
            }
            await verifyMove(previous, next, fiber, from, to, action, e, opts)
          }
        }
      }
    },
    incomplete: (reason) => problems.add(reason),
  })
  if (graph && fields.size) e.receipts.push(graph.receipt, ...graph.certs)
  for (const [node, component] of fields) {
    if (e.refuted(INDEX, node, component)) continue
    for (const reason of problems) e.incomplete(INDEX, node, component, reason)
    if (graph) e.describe(INDEX, node, component, graph.summary)
  }
  if (!fields.size) for (const reason of problems) e.limit([INDEX], reason, new Set([tree.root.component.node.getSourceFile()]))
}
