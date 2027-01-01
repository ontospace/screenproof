import { flatMapAsync } from "../../../lang/ts/async"
import type { Node } from "../../../lang/ts"
import { collectTerms, evaluate, type Scalar, type Term } from "../../../verify/hydration/terms"
import type { SourceExecution } from "../../../verify/jsx-audit/execution"
import { bounded, type Element, type Path, type State, type Value } from "../../../verify/jsx-audit/model"
import { allocateRecord, readArray } from "../../../verify/jsx-audit/properties"

export type Rendered =
  | { readonly kind: "gap"; readonly at: Node; readonly reason: string }
  | { readonly kind: "text"; readonly value: Term; readonly at: Node }
  | { readonly kind: "element"; readonly element: Element; readonly children: readonly Rendered[] }

export class JsxLayoutGap extends Error {
  constructor(
    readonly at: Node,
    reason: string
  ) {
    super(reason)
  }
}

/** Expand the value returned by the render entry, including nested component
 * calls and fragments. Discarded JSX allocations are never mounted. */
export const expandRender = async (execution: SourceExecution, state: State, value: Value, at: Node, depth = 0): Promise<readonly Path<readonly Rendered[]>[]> => {
  const gap = (at: Node, reason: string): Path<readonly Rendered[]>[] => [{ state, value: [{ kind: "gap", at, reason }] }]
  if (depth > 32) return gap(at, "JSX rendering exceeded 32 nested calls or child arrays.")
  const sequence = async (children: readonly Value[]): Promise<Path<readonly Rendered[]>[]> => {
    let paths: Path<readonly Rendered[]>[] = [{ state, value: [] }]
    for (const child of children) {
      paths = bounded(
        execution.model,
        at,
        await flatMapAsync(paths, async (prior) =>
          (await expandRender(execution, prior.state, child, at, depth + 1)).map((next) => ({ state: next.state, value: [...prior.value, ...next.value] }))
        )
      )
    }
    return paths
  }
  const array = readArray(state, value)
  if (array !== undefined) return await sequence(array)
  switch (value.kind) {
    case "null":
    case "undefined":
    case "optional-short":
      return [{ state, value: [] }]
    case "scalar":
      return [{ state, value: value.term.sort === "Bool" ? [] : [{ kind: "text", value: value.term, at }] }]
    case "element": {
      const { target, props, node, children } = value
      if (target.kind === "builtin" && target.name === "fragment") return await sequence(children)
      if (target.kind === "function") {
        const fields = new Map(props.fields)
        fields.delete("key")
        const args = allocateRecord(state, { ...props, fields })
        return bounded(
          execution.model,
          node,
          await flatMapAsync(
            await execution.invoke(args.state, target, [args.value], node),
            async (result) => await expandRender(execution, result.state, result.value, node, depth + 1)
          )
        )
      }
      if (target.kind !== "scalar" || target.term.sort !== "String") return gap(node, "The mounted component has an unresolved host tag or runtime implementation.")
      return (await sequence(children)).map((next) => ({ state: next.state, value: [{ kind: "element", element: value, children: next.value }] }))
    }
    case "throw":
    case "opaque":
      return gap(at, value.reason)
    default:
      return gap(at, "The render path returns a value without modeled host DOM semantics.")
  }
}

const valueTerms = (state: State, value: Value, terms: Term[], seen: Set<number>): void => {
  if (value.kind === "scalar") terms.push(value.term)
  if (value.kind !== "record" || seen.has(value.id)) return
  seen.add(value.id)
  for (const field of state.heap.get(value.id)?.fields.values() ?? []) valueTerms(state, field.value, terms, seen)
}

const documentTerms = (state: State, nodes: readonly Rendered[], terms: Term[], seen: Set<number>): void => {
  for (const node of nodes) {
    if (node.kind === "gap") continue
    if (node.kind === "text") {
      terms.push(node.value)
      continue
    }
    valueTerms(state, node.element.target, terms, seen)
    for (const [name, field] of node.element.props.fields) if (name !== "children" && name !== "key") valueTerms(state, field.value, terms, seen)
    documentTerms(state, node.children, terms, seen)
  }
}

export interface RenderAssignment {
  readonly values: ReadonlyMap<string, Scalar>
  readonly inputs: Readonly<Record<string, boolean | string | number>>
}

/** Finite JS path enumeration uses actual branch terms, declared input domains,
 * and the rendered value terms. Empty or contradictory paths emit no tree. */
export const visitRenderAssignments = (result: Path<readonly Rendered[]>, at: Node, spend: () => string | undefined, visit: (input: RenderAssignment) => void): void => {
  const { state, value } = result
  const terms: Term[] = [...state.conditions]
  documentTerms(state, value, terms, new Set())
  const { variables } = collectTerms(terms)
  const domains = variables.map((variable) => variable.domain ?? (variable.sort === "Bool" ? [false, true] : undefined))
  const unknown = domains.findIndex((domain) => domain === undefined)
  if (unknown !== -1) throw new JsxLayoutGap(at, `JSX layout needs a finite domain for '${variables[unknown]!.label}'.`)
  const input = new Map<string, Scalar>()
  const walk = (index: number): void => {
    const issue = spend()
    if (issue !== undefined) throw new JsxLayoutGap(at, issue)
    if (index === variables.length) {
      const conditions = state.conditions.map((condition) => evaluate(condition, input))
      if (conditions.includes(false)) return
      if (conditions.some((condition) => condition !== true)) throw new JsxLayoutGap(at, "A JSX branch condition could not be replayed with its JavaScript values.")
      visit({
        values: input,
        inputs: Object.fromEntries(
          variables.map(({ id, label }) => {
            const value = input.get(id)!
            return [label, typeof value === "bigint" || (typeof value === "number" && (!Number.isFinite(value) || Object.is(value, -0))) ? String(value) : value]
          })
        ),
      })
      return
    }
    for (const value of domains[index]!) {
      input.set(variables[index]!.id, value)
      walk(index + 1)
    }
  }
  if (variables.length > 64) throw new JsxLayoutGap(at, "JSX layout exceeded 64 symbolic input slots.")
  walk(0)
}
