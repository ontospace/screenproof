import { nextDown, nextUp, pointInterval, type Interval } from "../layout/interval"

const bits = new DataView(new ArrayBuffer(8))

const dyadic = (value: number): { readonly significand: bigint; readonly exponent: bigint } => {
  bits.setFloat64(0, value, false)
  const raw = bits.getBigUint64(0, false)
  const exponent = (raw >> 52n) & 0x7ffn
  const fraction = raw & 0xfffffffffffffn
  return exponent === 0n ? { significand: fraction, exponent: -1074n } : { significand: fraction | 0x10000000000000n, exponent: exponent - 1075n }
}

/** Enclose a decimal algorithm constant rounded to binary64. */
export const decimal = (value: number): Interval => (Number.isSafeInteger(value) ? pointInterval(value) : { lo: nextDown(value), hi: nextUp(value) })

const scalarPower = (base: number, numerator: number, denominator: number): Interval => {
  if (base === 0 || base === 1) return pointInterval(base)
  const x = dyadic(base)
  const exponentNumerator = BigInt(numerator)
  const exponentDenominator = BigInt(denominator)
  const target = x.significand ** exponentNumerator
  const targetExp = x.exponent * exponentNumerator
  // y brackets x^(n/d) exactly when the dyadic y^d brackets x^n.
  const compare = (y: number): number => {
    const candidate = dyadic(y)
    const significand = candidate.significand ** exponentDenominator
    const shift = candidate.exponent * exponentDenominator - targetExp
    const lhs = shift >= 0n ? significand << shift : significand
    const rhs = shift >= 0n ? target : target << -shift
    return lhs === rhs ? 0 : lhs < rhs ? -1 : 1
  }

  // Math.pow supplies a fast estimate. The exact comparisons, rather than a libm
  // accuracy assumption, establish the bounds. If needed, bisect ordered float bits.
  const estimate = Math.pow(base, numerator / denominator)
  const lo = Math.max(0, nextDown(nextDown(estimate)))
  const hi = nextUp(nextUp(estimate))
  if (Number.isFinite(hi) && compare(lo) <= 0 && compare(hi) >= 0) return { lo, hi }
  let left = 0n
  let right = 0x7fefffffffffffffn
  if (compare(Number.MAX_VALUE) < 0) return { lo: Number.MAX_VALUE, hi: Number.POSITIVE_INFINITY }
  while (right - left > 1n) {
    const mid = (left + right) >> 1n
    bits.setBigUint64(0, mid, false)
    if (compare(bits.getFloat64(0, false)) <= 0) left = mid
    else right = mid
  }
  bits.setBigUint64(0, left, false)
  const lower = bits.getFloat64(0, false)
  bits.setBigUint64(0, right, false)
  return { lo: lower, hi: bits.getFloat64(0, false) }
}

/** Outward-rounded positive rational power on nonnegative inputs. */
export const rationalPower = (range: Interval, numerator: number, denominator: number): Interval => {
  const lo = Math.max(0, range.lo)
  const hi = Math.max(0, range.hi)
  if (!Number.isFinite(lo) || !Number.isFinite(hi)) return { lo: Number.NaN, hi: Number.NaN }
  const lower = scalarPower(lo, numerator, denominator)
  if (lo === hi) return lower
  return { lo: lower.lo, hi: scalarPower(hi, numerator, denominator).hi }
}
