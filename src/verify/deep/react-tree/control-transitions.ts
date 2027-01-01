import { chain, describeValue, done, fork, literal, UNDEFINED, type RunState } from "../../react/model"
import { calc, choose, concrete } from "../../react/values"
import { type DeepEvidence, withInputs } from "./evidence"
import { sameLineage } from "./react-keys"
import { proveEventInduction } from "./event-induction"
import { visitUpdates } from "./event-graph"
import { type HostElement, type RootEnvironment, type TreePath } from "./runtime"
import type { ReactTreeDeepOptions } from "./index"

const CONTROL = "controlled-uncontrolled-transition"
const FIELDS = new Set(["textarea", "input", "select"])
const modes = async (host: HostElement, state: RunState) => {
  const { props, tag } = host.node
  const type = props.get("type") ?? UNDEFINED
  const check = tag === "input" ? calc("or", calc("===", type, literal("checkbox")), calc("===", type, literal("radio"))) : literal(false)
  const observed = (s: RunState, key: string) => choose(s, props.get(key) ?? UNDEFINED, "nullish")
  return await chain(
    choose(state, check),
    async (a, isCheck) =>
      await chain(
        observed(a, "value"),
        async (b, empty) =>
          await chain(observed(b, "checked"), async (c, unset) =>
            done(c, {
              model: "FormInput(" + (isCheck ? "CheckField" : "ValueField") + ", " + (empty ? "Missing" : "Supplied") + ", " + (unset ? "Missing" : "Supplied") + ")",
              mode: (isCheck ? unset : empty) ? "uncontrolled" : "controlled",
            })
          )
      )
  )
}

const compare = async (
  tree: TreePath,
  fields: readonly HostElement[],
  next: TreePath,
  detail: string,
  witness: readonly string[],
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions
) => {
  for (const field of fields) {
    const current = next.hosts.find((h) => h.id === field.id && h.node.tag === field.node.tag)
    if (!current || !current.fiber.reused) continue
    const moved = tree.siblings.find(
      (slot) => slot.keyed && (field.id === slot.id || field.id.startsWith(slot.id + "/")) && next.siblings.some((item) => item.id === slot.id && item.position !== slot.position)
    )
    const target = moved && next.siblings.find((slot) => slot.id === moved.id)
    const movement = moved && target ? " Retained key " + describeValue(moved.key) + " moved from position " + moved.position + " to " + target.position + "." : ""
    const match = sameLineage(field.lineage, current.lineage)
    const observations = await chain(choose(fork(next.state), match), async (state, retained) =>
      !retained
        ? []
        : await chain(await modes(field, state), async (before, first) => await chain(await modes(current, before), async (after, last) => done(after, { first, last })))
    )
    for (const pair of observations) {
      const rt = field.fiber.rt
      if (pair.kind !== "done") {
        evidence.incomplete(CONTROL, field.node.node, rt.component.name, "The input's source of control could not be resolved.")
        continue
      }
      const { first, last } = pair.value
      await evidence.project(
        rt,
        opts,
        CONTROL,
        field.node.node,
        pair.state,
        "react/ReconcileHydration",
        "StableBinding(" + first.model + ", " + last.model + ")",
        "The retained form field keeps its control mode across the checked commits.",
        (inputs) => ({
          witness,
          message: "A retained <" + field.node.tag + "> changes from " + first.mode + " to " + last.mode + ".",
          counterexample: withInputs("Mount " + first.mode + " -> " + detail + " -> render " + last.mode + "." + movement, inputs),
        })
      )
    }
  }
}

const controls = (path: TreePath) => path.hosts.filter((h) => FIELDS.has(h.node.tag) && !h.hidden)

const fieldModes = (path: TreePath) =>
  new Map(
    controls(path).map((h) => {
      const type = concrete(h.node.props.get("type") ?? UNDEFINED)
      const check = h.node.tag === "input" ? calc("or", calc("===", type, literal("checkbox")), calc("===", type, literal("radio"))) : literal(false)
      const missing = (key: string) => calc("nullish", concrete(h.node.props.get(key) ?? UNDEFINED))
      const empty = calc("or", calc("and", check, missing("checked")), calc("and", calc("!", check), missing("value")))
      return [JSON.stringify([h.id, h.node.tag]), concrete(empty)]
    })
  )

export const checkControls = async (origin: RootEnvironment, tree: TreePath, opts: ReactTreeDeepOptions, evidence: DeepEvidence) => {
  const fields = new Map<HostElement["node"]["node"], string>()
  const problems = new Set<string>()
  const graph = await visitUpdates(origin, tree, opts, {
    code: CONTROL,
    close: async (mounted, events) => proveEventInduction(origin, mounted, opts, CONTROL, events, fieldModes),
    onVisit: (path) => {
      for (const field of controls(path)) fields.set(field.node.node, field.fiber.rt.component.name)
    },
    onCommit: async (edge) => compare(edge.tree, controls(edge.tree), edge.next, edge.action, edge.witness, evidence, opts),
    incomplete: (reason) => problems.add(reason),
  })
  if (graph && fields.size) evidence.receipts.push(graph.receipt, ...graph.certs)
  for (const [node, component] of fields) {
    if (evidence.refuted(CONTROL, node, component)) continue
    for (const reason of problems) evidence.incomplete(CONTROL, node, component, reason)
    if (graph) evidence.describe(CONTROL, node, component, graph.summary)
  }
  if (!fields.size) for (const reason of problems) evidence.limit([CONTROL], reason, new Set([tree.root.component.node.getSourceFile()]))
}
