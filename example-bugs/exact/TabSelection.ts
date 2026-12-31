/**
 * Exact / Bayleaf-verified UI machine bug:
 * Closing the last tab decrements `count` without clamping `selected`, violating
 * `selected < count` when the active tab is at the end of the strip.
 */
type State = { readonly count: number; readonly selected: number }
type Msg = { readonly kind: "open" } | { readonly kind: "close" } | { readonly kind: "selectNext" }

export const init = (): State => ({ count: 1, selected: 0 })

export const update = (state: State, msg: Msg): { readonly state: State } => {
  if (msg.kind === "open") {
    return { state: { count: state.count + 1, selected: state.selected } }
  }
  if (msg.kind === "close") {
    const nextCount = state.count > 1 ? state.count - 1 : 1
    return { state: { count: nextCount, selected: state.selected } }
  }
  const nextSelected = state.selected + 1 < state.count ? state.selected + 1 : state.selected
  return { state: { count: state.count, selected: nextSelected } }
}

export const invariant = (state: State): boolean => state.count >= 1 && state.selected >= 0 && state.selected < state.count
