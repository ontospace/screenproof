import { compareMounts, type Comparison } from "./compare"
import type { Mounted, MountResult } from "./mount"
import { branch, initialState, type Site } from "./render-ir"
import { evaluate, literal, type Scalar } from "./terms"

const flatten = (nodes: readonly Mounted[], values: ReadonlyMap<string, Scalar>, steps: { left: number }): Mounted[] | undefined => {
  const formed: Mounted[] = []
  for (const node of nodes) {
    if (--steps.left < 0) return undefined
    if (node.kind === "opaque") return undefined
    if (node.kind === "fault") {
      formed.push(node)
      continue
    }
    if (node.kind === "text") {
      const text = evaluate(node.value, values)
      if (typeof text !== "string") return undefined
      formed.push({ ...node, value: literal(text) })
      continue
    }
    if (node.kind === "host") {
      if (node.attrIssues.length) return undefined
      const attrs = []
      for (const attribute of node.attrs) {
        const present = evaluate(attribute.present, values)
        if (present === false) continue
        const value = evaluate(attribute.value, values)
        if (present !== true || typeof value !== "string") return undefined
        attrs.push({ name: attribute.name, present: literal(true), value: literal(value) })
      }
      const suppression = evaluate(node.suppress, values)
      const children = flatten(node.children, values, steps)
      if (typeof suppression !== "boolean" || !children) return undefined
      formed.push({ ...node, attrs, children, suppress: literal(suppression) })
      continue
    }
    if (node.kind !== "repeat") return undefined
    const length = evaluate(node.source.length, values)
    if (typeof length !== "bigint" || length > 128n || length < 0n || node.index.kind !== "variable") return undefined
    if (node.source.selection && (node.source.selection.indexDependent || evaluate(node.source.selection.source.length, values) !== length)) return undefined
    for (let i = 0n; i < length; i++) {
      const atIndex = new Map(values).set(node.index.id, i)
      const chosen = node.cases.find((candidate) => candidate.state.guards.every((guard) => evaluate(guard, atIndex) === true))
      if (!chosen || chosen.state.issues.length) return undefined
      const fragment = flatten(chosen.value.nodes, atIndex, steps)
      if (!fragment) return undefined
      formed.push(...fragment)
    }
  }
  return formed
}

export const replayDifference = (server: MountResult, client: MountResult, site: Site, values: ReadonlyMap<string, Scalar>, suppressed: boolean): boolean => {
  const ssr = flatten(server.nodes, values, { left: 2_048 })
  const csr = flatten(client.nodes, values, { left: 2_048 })
  if (!ssr || !csr) return false
  const output: Comparison = { differences: [], issues: [] }
  const state = initialState(site.file)
  compareMounts(branch(state, { nodes: ssr, identities: [] }), branch(state, { nodes: csr, identities: [] }), site, output)
  return output.differences.some((difference) => difference.suppressed === suppressed && evaluate(difference.term, values) === true)
}
