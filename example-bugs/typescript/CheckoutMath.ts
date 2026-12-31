/**
 * Financial math bugs caught by Z3 BMC:
 * 1. `calculateTotal` lets stacked fixed + percentage discounts drive the total negative.
 * 2. Float multiplication (`subtotal * 0.15`) without rounding leaks fractional cents.
 * 3. `submitCheckout` generates a fresh random idempotency key on each call instead of reusing one.
 */
export const calculateTotal = (subtotal: number, discountPct: number, couponAmount: number): number => {
  const pctDiscount = subtotal * (discountPct / 100)
  return subtotal - pctDiscount - couponAmount
}

export const estimateTax = (subtotal: number): number => {
  const taxAmount = subtotal * 0.15
  return taxAmount
}

export const submitCheckout = async (total: number): Promise<Response> => {
  const idempotencyKey = crypto.randomUUID()
  return fetch("/api/checkout", {
    method: "POST",
    headers: { "Idempotency-Key": idempotencyKey },
    body: JSON.stringify({ total }),
  })
}
