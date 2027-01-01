/**
 * Native TypeScript-to-Dafny contracts verified with Bayleaf (`//@` directives):
 * - `allocatePlatformFee` is proved: for non-negative `amountCents`, the fee
 *   never exceeds the gross amount and the net payout stays non-negative.
 * - `splitEscrow` is refuted (`ts/contract-violation`): rounding both legs down
 *   loses 1 cent on odd amounts, breaking cent conservation.
 */

export function allocatePlatformFee(amountCents: number): number {
  //@ requires Number.isSafeInteger(amountCents) && amountCents >= 0
  //@ ensures \result >= 0 && \result <= amountCents
  if (amountCents < 100) {
    return 0
  }
  return (amountCents - (amountCents % 10)) / 10
}

export function splitEscrow(totalCents: number): number {
  //@ requires Number.isSafeInteger(totalCents) && totalCents >= 0
  //@ ensures \result + \result == totalCents
  return (totalCents - (totalCents % 2)) / 2
}
