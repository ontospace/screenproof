// lightningcss stores numbers as 32-bit floats. These helpers recover the authored decimal, or report that it is lost.

/** Every numeric run in the text has at most six digits and no exponent, so one 32-bit float identifies it. */
export const singlePrecisionSafe = (text: string): boolean => !/\d[\d.]{7,}|\d{7,}|[\d.]e[+-]?\d/i.test(text)

/** The shortest decimal that rounds to this 32-bit float. It equals any authored decimal of six digits or fewer. */
export const shortestSingle = (value: number): number => {
  if (!Number.isFinite(value) || value === 0) return value
  for (let digits = 1; digits <= 9; digits += 1) {
    const candidate = Number(value.toPrecision(digits))
    if (Math.fround(candidate) === Math.fround(value)) return candidate
  }
  return value
}

/** A typed percentage is a fraction. Recover the authored percent amount. */
export const percentAmount = (fraction: number): number => {
  const amount = fraction * 100
  for (let digits = 1; digits <= 7; digits += 1) {
    const candidate = Number(amount.toPrecision(digits))
    if (Math.fround(Math.fround(candidate) / 100) === Math.fround(fraction) || Math.fround(candidate / 100) === Math.fround(fraction)) return candidate
  }
  return amount
}
