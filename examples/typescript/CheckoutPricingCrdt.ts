/**
 * Financial & distributed-systems bounded model checking bugs:
 * - `deep/systems/financial-float-arithmetic`: IEEE-754 float math on currency.
 * - `deep/systems/financial-negative-total`: stacked discounts can drive total < 0.
 * - `deep/systems/crdt-merge-non-commutative`: `>=` tie-breaking depends on merge order.
 */

export function calculateCheckoutTotal(subtotal: number, pctDiscount: number, fixedCoupon: number): number {
  const taxAmount = subtotal * 0.08
  return subtotal * (1 - pctDiscount) + taxAmount - fixedCoupon
}

export interface CartReplica {
  readonly ts: number
  readonly val: string
}

export function mergeCartReplicas(a: CartReplica, b: CartReplica): CartReplica {
  return a.ts >= b.ts ? a : b
}
