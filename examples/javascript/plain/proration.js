/**
 * Billing helpers with no types. Each exported function with a bug has a safe
 * version. A caller can pass any JavaScript value, so the checks use all kinds.
 */

// Bug: a zero day count, or null from JSON, divides by zero.
export function dailyRate(total, days) {
  return total / days
}

export function safeDailyRate(total, days) {
  if (typeof total !== "number" || typeof days !== "number" || days === 0) return 0
  return total / days
}

const TIERS = [10, 25, 50]

// Bug: `<=` reads one element past the end.
export function tierSum() {
  let sum = 0
  for (let i = 0; i <= TIERS.length; i++) sum += TIERS[i]
  return sum
}

export function safeTierSum() {
  let sum = 0
  for (let i = 0; i < TIERS.length; i++) sum += TIERS[i]
  return sum
}

// Bug: the result is larger than the largest safe integer.
export function nextInvoiceId() {
  return 9007199254740991 + 2
}

export function safeNextInvoiceId() {
  return 9007199254740991n + 2n
}

// Bug: a failed charge never changes the loop condition.
export function retryCharge() {
  let attempts = 0
  while (attempts < 3) {
    attempts += 0
  }
  return attempts
}

export function safeRetryCharge() {
  let attempts = 0
  while (attempts < 3) {
    attempts += 1
  }
  return attempts
}
