import type { Mounted, MountedIdentity, MountResult } from "../hydration/mount"
import type { Branch, RenderContext, RenderState, Value } from "../hydration/render-ir"
import { allocate, UNDEFINED } from "../hydration/render-ir"
import { Execution } from "../hydration/execute"
import { conditionOf, jsString } from "../hydration/render-values"
import { and, literal, not, textEqual, TRUE, type Term } from "../hydration/terms"

interface Observation {
  readonly identity: MountedIdentity
  readonly state: RenderState
  readonly conditions: readonly Term[]
}

export interface IdentityObligation {
  readonly site: MountedIdentity["site"]
  readonly property: string
  readonly code: "broken-memo-inline-prop" | "context-provider-inline-value"
  readonly message: string
  readonly conditions: readonly Term[]
  readonly violation: Term
  readonly issue?: string
}

const observed = (tree: Branch<MountResult>): Observation[] => {
  const entries: Observation[] = []
  const visit = (value: MountResult, state: RenderState, parents: readonly Term[]): void => {
    const conditions = [...parents, ...state.guards]
    for (const identity of value.identities) entries.push({ identity, state, conditions })
    const visitNodes = (children: readonly Mounted[]): void => {
      for (const child of children) {
        if (child.kind === "host") visitNodes(child.children)
        if (child.kind === "repeat") for (const item of child.cases) visit(item.value, item.state, conditions)
      }
    }
    visitNodes(value.nodes)
  }
  visit(tree.value, tree.state, [])
  return entries
}

const fresh = (value: Value): boolean => {
  return "ref" in value && (value.ref.startsWith("initial:") || value.ref.startsWith("update:"))
}

const sameKey = (a: Value, b: Value): Term | undefined => {
  if (a.tag === "undefined" && b.tag === "undefined") return TRUE
  if (a.tag === "undefined" || b.tag === "undefined") return literal(false)
  const left = jsString(a)
  const right = jsString(b)
  return left && right ? textEqual(left, right) : undefined
}

const differentAllocation = (a: Value, b: Value): boolean => "ref" in a && "ref" in b && a.ref !== b.ref && (fresh(a) || fresh(b))

export const identityObligations = async (
  ctx: RenderContext,
  before: Branch<MountResult>,
  after: Branch<MountResult>,
  entry: import("../../lang/ts").Node
): Promise<IdentityObligation[]> => {
  const decisions: IdentityObligation[] = []
  const ex = new Execution(ctx)
  const left = observed(before)
  const right = observed(after)
  for (const a of left) {
    for (const b of right) {
      const x = a.identity
      const y = b.identity
      if (x.kind !== y.kind || x.id !== y.id || x.path !== y.path) continue
      const keys = sameKey(x.key, y.key)
      const conditions = [...a.conditions, ...b.conditions]
      const code: IdentityObligation["code"] = x.kind === "memo" ? "broken-memo-inline-prop" : "context-provider-inline-value"
      const props = x.kind === "provider" ? ["value"] : [...x.props.keys()]
      for (const prop of props) {
        const old = x.props.get(prop) ?? UNDEFINED
        const next = y.props.get(prop) ?? UNDEFINED
        if (!differentAllocation(old, next)) continue
        const property = `${x.name}.${prop}`
        const message =
          x.kind === "provider"
            ? "The same React context provider can publish a new value identity on a repeat render."
            : `Prop "${prop}" can allocate a different identity on a repeat render of ${x.name}, defeating memo equality.`
        const base = { site: x.site, property, code, message, conditions }
        if (!keys) {
          decisions.push({ ...base, violation: TRUE, issue: "Component identity depends on a key outside the render model." })
          continue
        }
        if (x.kind === "provider" || !x.compare) {
          decisions.push({ ...base, violation: keys })
          continue
        }
        // For a custom comparator, the allocation is causal only if retaining
        // the previous prop would have allowed this same component to bail out.
        const joined = { ...b.state, writes: new Map([...a.state.writes, ...b.state.writes]) }
        const identity = allocate(ctx, joined, entry)
        const prev: Value = { tag: "object", ref: identity.value + "/prev", fields: x.props }
        const curr: Value = { tag: "object", ref: identity.value + "/next", fields: y.props }
        const stable: Value = { tag: "object", ref: identity.value + "/stable", fields: new Map(y.props).set(prop, old) }
        const actual = await ex.invoke(identity.state, x.compare, [prev, curr], entry)
        const substituted = await ex.invoke(identity.state, x.compare, [prev, stable], entry)
        for (const result of actual) {
          for (const fixed of substituted) {
            const changed = conditionOf(result.value)
            const unchanged = conditionOf(fixed.value)
            if (!changed || !unchanged || result.state.issues.length > b.state.issues.length || fixed.state.issues.length > b.state.issues.length) {
              decisions.push({ ...base, violation: keys, issue: "The custom memo comparator is outside the deterministic render model." })
            } else {
              decisions.push({ ...base, violation: and(keys, not(changed), unchanged), conditions: [...conditions, ...result.state.guards, ...fixed.state.guards] })
            }
          }
        }
      }
    }
  }
  return decisions
}
