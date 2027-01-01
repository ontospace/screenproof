import type { TsNode } from "../ast-utils"
import { heapAlloc, heapKey } from "./bindings"
import { api, gap, literal, opaque, ReactExplorationLimit, type RunState, type Value } from "./model"
import { concrete } from "./values"

const sentinel = api("symbol:registered:react.memo_cache_sentinel")

/** React DOM 19's useMemoCache has its own ordinal, independent of hook slots.
 * A new render shallow-copies committed rows. A render-phase update reuses the
 * in-progress rows. An initial suspension may discard all of them before retry.
 * The compiler's guards and stores execute through normal JS heap operations. */
export const compilerCache = (state: RunState, node: TsNode, raw: Value): Value => {
  const slot = "compiler:" + state.compilerCacheIndex++
  const size = concrete(raw)
  const unsupported = (reason: string) => {
    gap(state, node, reason)
    return opaque(state, node)
  }
  if (state.phase !== "render") return unsupported("The React Compiler cache was requested outside a render.")
  if (size.kind !== "literal" || typeof size.value !== "number" || !Number.isInteger(size.value) || size.value < 0 || size.value > 0xffff_ffff)
    return unsupported("The React Compiler cache size is not a resolved array length.")
  const count = size.value
  const previous = state.memoSlots.get(slot)?.value
  if (previous !== undefined) {
    if (previous.kind !== "heap" || previous.type !== "array") return unsupported("The React Compiler cache row has no resolved storage.")
    const priorSize = state.heap.get(heapKey(previous.id, "length"))
    if (priorSize?.kind !== "literal" || priorSize.value !== count) return unsupported("The React Compiler cache size changed between renders.")
    if (state.resumeRender) return previous
  }
  // Account for the entire materialized array, even when source never reads it.
  if (!state.work) return unsupported("The render has no exploration budget for compiler cache cells.")
  if ((state.work.remaining -= count) < 0) throw new ReactExplorationLimit("React exploration exceeded maxStateCells while allocating compiler cache rows.")
  const row = { ...heapAlloc(state, "array", [["length", literal(count)]]), intrinsic: "CompilerCache" as const }
  for (let i = 0; i < count; i++) {
    const value = previous ? state.heap.get(heapKey(previous.id, String(i))) : sentinel
    if (value === undefined) return unsupported("An escaped React Compiler cache row has a missing cell.")
    state.heap.set(heapKey(row.id, String(i)), value)
  }
  state.memoSlots.set(slot, { value: row, deps: [] })
  return row
}
