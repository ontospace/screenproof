/**
 * Exact / Bayleaf-verified multi-field conservation bug:
 * The ledger invariant requires `available + reserved + spent === limit` with all
 * balances non-negative. Every individual branch looks reasonable, yet
 * `reserve(10) -> settle(5) -> release(10)` leaves `reserved` negative and
 * violates conservation unless `release` checks `reserved`.
 */
type State = {
  readonly available: number
  readonly reserved: number
  readonly spent: number
  readonly limit: number
}

type Msg = { readonly kind: "reserve"; readonly amount: number } | { readonly kind: "settle"; readonly amount: number } | { readonly kind: "release"; readonly amount: number }

export const init = (): State => ({ available: 100, reserved: 0, spent: 0, limit: 100 })

export const update = (state: State, msg: Msg): { readonly state: State } => {
  if (msg.kind === "reserve") {
    if (msg.amount >= 0 && msg.amount <= state.available) {
      return { state: { available: state.available - msg.amount, reserved: state.reserved + msg.amount, spent: state.spent, limit: state.limit } }
    }
    return { state }
  }
  if (msg.kind === "settle") {
    if (msg.amount >= 0 && msg.amount <= state.reserved) {
      return { state: { available: state.available, reserved: state.reserved - msg.amount, spent: state.spent + msg.amount, limit: state.limit } }
    }
    return { state }
  }
  if (state.reserved > 0 && msg.amount >= 0 && msg.amount <= state.limit) {
    return { state: { available: state.available + msg.amount, reserved: state.reserved - msg.amount, spent: state.spent, limit: state.limit } }
  }
  return { state }
}

export const invariant = (state: State): boolean =>
  state.available >= 0 && state.reserved >= 0 && state.spent >= 0 && state.available + state.reserved + state.spent === state.limit
