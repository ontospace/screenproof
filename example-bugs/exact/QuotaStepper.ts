/**
 * Exact / Bayleaf-verified UI machine bug:
 * Decrementing without a floor guard lets `count` go negative, refuting `invariant`.
 */
type State = { readonly count: number; readonly max: number }
type Msg = { readonly kind: "inc" } | { readonly kind: "dec" } | { readonly kind: "reset" }

export const init = (): State => ({ count: 0, max: 10 })

export const update = (state: State, msg: Msg): { readonly state: State } => {
  if (msg.kind === "inc") {
    const next = state.count < state.max ? state.count + 1 : state.max
    return { state: { count: next, max: state.max } }
  }
  if (msg.kind === "dec") {
    return { state: { count: state.count - 1, max: state.max } }
  }
  return { state: { count: 0, max: state.max } }
}

export const invariant = (state: State): boolean => state.max >= 0 && state.count >= 0 && state.count <= state.max
