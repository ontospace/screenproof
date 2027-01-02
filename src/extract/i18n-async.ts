import type * as ts from "../lang/ts"
import { markOpen, type Context, type PromiseValue, type State } from "./i18n-model"

const canMerge = <T>(current: ReadonlyMap<number, T>, before: ReadonlyMap<number, T>, after: ReadonlyMap<number, T>): boolean =>
  [...after].every(([id, value]) => before.get(id) === value || !before.has(id) || current.get(id) === before.get(id))

const merge = <T>(current: Map<number, T>, before: ReadonlyMap<number, T>, after: ReadonlyMap<number, T>): void => {
  for (const [id, value] of after) if (!before.has(id) || before.get(id) !== value) current.set(id, value)
}

export const applyContinuation = (ctx: Context, node: ts.Node, state: State, continuation: PromiseValue["continuation"]): "applied" | "conflict" | "unreachable" => {
  if (!continuation) return "applied"
  const { before, after } = continuation
  if (
    !canMerge(state.cells, before.cells, after.cells) ||
    !canMerge(state.heap, before.heap, after.heap) ||
    !canMerge(state.configurations, before.configurations, after.configurations)
  ) {
    markOpen(ctx, node, "An awaited translation helper overlaps an intervening shared-state update.")
    return "conflict"
  }
  for (const [input, result] of after.constraints) {
    const existing = state.constraints.get(input)
    if (!existing) continue
    if (existing.fixed !== undefined && result.fixed !== undefined && existing.fixed !== result.fixed) return "unreachable"
    const fixed = existing.fixed ?? result.fixed
    if (fixed !== undefined && (existing.excludes.has(fixed) || result.excludes.has(fixed))) return "unreachable"
  }
  merge(state.cells, before.cells, after.cells)
  merge(state.heap, before.heap, after.heap)
  merge(state.configurations, before.configurations, after.configurations)
  for (const [input, result] of after.constraints) {
    const existing = state.constraints.get(input)
    const fixed = existing?.fixed ?? result.fixed
    state.constraints.set(input, { ...(fixed === undefined ? {} : { fixed }), excludes: new Set([...(existing?.excludes ?? []), ...result.excludes]) })
    if (fixed !== undefined) state.inputs.set(input, fixed)
  }
  return "applied"
}
