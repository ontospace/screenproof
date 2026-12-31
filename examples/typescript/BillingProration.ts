/**
 * Zero-annotation TypeScript auto-proof bugs:
 * Screenproof extracts proof obligations directly from plain TypeScript with no
 * JSDoc tags or comments required.
 *
 * Caught rules:
 * - `ts/div-by-zero`
 * - `ts/bounds-out-of-range`
 * - `ts/unsafe-non-null-assertion`
 * - `ts/integer-overflow-nan`
 * - `ts/non-termination`
 */

export function prorateDailyCharge(totalCents: number, billingDays: number): number {
  if (billingDays >= 0) {
    return totalCents / billingDays
  }
  return 0
}

export function seatTierLabel(tiers: readonly string[]): string {
  return tiers[tiers.length]!
}

export function lookupCustomerDiscount(discounts: Map<string, number>, customerId: string): number {
  return discounts.get(customerId)!
}

export function computeLedgerSequence(): number {
  return Number.MAX_SAFE_INTEGER + 10
}

export function retrySettlementWindow(pendingIds: readonly string[]): void {
  while (pendingIds.length > 0) {
    console.warn(pendingIds[0])
  }
}
