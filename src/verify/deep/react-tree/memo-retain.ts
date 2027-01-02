import { heapAlloc, heapKey } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { propertyEntries } from "../../react/expressions"
import { componentArguments } from "../../react/lifecycle"
import { chain, done, gap, literal, UNDEFINED, type RunState, type Runtime, type Outcome, type Value } from "../../react/model"
import { calc, choose, concrete, valueKey } from "../../react/values"
import type { Fiber } from "./runtime"

const sameContext = (old: Fiber, current: RunState): Value => {
  let unchanged = literal(true)
  for (const { context: raw } of old.state.contexts) {
    const context = concrete(raw)
    const id = valueKey(context)
    const fallback = context.kind === "heap" && context.type === "context" ? old.state.heap.get(heapKey(context.id, "defaultValue")) : undefined
    const get = (state: RunState) => state.contextValues?.get(id) ?? fallback ?? UNDEFINED
    unchanged = calc("and", unchanged, calc("same", get(old.state), get(current)))
  }
  return unchanged
}

const shallowEqual = (state: RunState, previous: Value, next: Value): Value | undefined => {
  const left = propertyEntries(state, previous),
    right = propertyEntries(state, next)
  if (!left || !right) return
  if (left.length !== right.length) return literal(false)
  const values = new Map(right)
  let all = literal(true)
  for (const [key, value] of left) {
    const other = values.get(key)
    if (!other) return literal(false)
    all = calc("and", all, calc("same", value, other))
  }
  return all
}

const normalizedRef = (value: Value | undefined): Value => {
  const ref = concrete(value ?? UNDEFINED)
  return ref.kind === "literal" && ref.value == null ? UNDEFINED : ref
}

const retainProps = async (
  rt: Runtime,
  s: RunState,
  old: Fiber,
  args: readonly Value[] | undefined,
  element: Fiber["element"],
  wrapper: NonNullable<Fiber["wrapper"]>
): Promise<readonly Outcome<boolean>[]> => {
  const before = old.view.args[0] ?? heapAlloc(s, "object")
  const next = (args ?? (await componentArguments(rt, (s.inputRevision ?? 0) + 1)))[0] ?? heapAlloc(s, "object")
  const site = wrapper.wrapper ?? rt.component.node
  const refMatches = calc("same", normalizedRef(old.element?.props.get("ref")), normalizedRef(element?.props.get("ref")))
  const comparator = wrapper.comparator === undefined ? UNDEFINED : concrete(wrapper.comparator)
  if (comparator.kind === "literal" && comparator.value == null) {
    const equal = shallowEqual(s, before, next)
    if (equal !== undefined) return choose(s, calc("and", equal, refMatches))
    gap(s, site, "Memo props do not have a closed own-property set.")
    return done(s, false)
  }
  if (comparator.kind !== "function") {
    gap(s, site, "The memo comparator has no resolved source body.")
    return done(s, false)
  }
  const phase = s.phase
  s.phase = "memo"
  return await chain(await invoke(rt, s, rt.global, site, comparator, [before, next]), async (after, comparison) => {
    after.phase = phase
    return choose(after, calc("and", calc("truth", comparison), refMatches))
  })
}
type RenderMode = "reuse-output" | "render-previous" | "render-next"

/** Memo compares the parent's prop update. An accepted comparison keeps
 * the previous props even when state or context still schedules the inner
 * component. Descendants have their own scheduling decisions. */
export const selectRender = async (
  rt: Runtime,
  state: RunState,
  old: Fiber | undefined,
  args: readonly Value[] | undefined,
  element: Fiber["element"],
  wrapper: Fiber["wrapper"],
  dirty: ReadonlySet<string> | undefined,
  parentRendered: boolean | undefined
): Promise<readonly Outcome<RenderMode>[]> => {
  if (!old) return done<RenderMode>(state, "render-next")
  const sameElement = (dirty !== undefined && !parentRendered) || (element !== undefined && old.element === element)
  const comparison = sameElement || !wrapper ? done(state, sameElement) : await retainProps(rt, state, old, args, element, wrapper)
  return await chain(comparison, async (next, equal) => {
    if (!equal) return done<RenderMode>(next, "render-next")
    if (dirty?.has(old.id)) return done<RenderMode>(next, "render-previous")
    return await chain(choose(next, sameContext(old, next)), async (path, unchanged) => done<RenderMode>(path, unchanged ? "reuse-output" : "render-previous"))
  })
}
