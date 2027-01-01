// Portable IEEE-754 outward-rounded interval arithmetic using DataView ULP stepping.

/** Closed real interval `[lo, hi]` with outward-rounded IEEE-754 bounds. */
export interface Interval {
  readonly lo: number
  readonly hi: number
}

const F64_BUF = new ArrayBuffer(8)
const F64_VIEW = new DataView(F64_BUF)

/** Return the smallest IEEE-754 float64 strictly greater than `x` (handles `-0`, `+0`, infinities, NaN). */
export const nextUp = (x: number): number => {
  if (Number.isNaN(x) || x === Number.POSITIVE_INFINITY) return x
  if (x === 0) return Number.MIN_VALUE
  F64_VIEW.setFloat64(0, x, false)
  let bits = F64_VIEW.getBigInt64(0, false)
  bits = x > 0 ? bits + 1n : bits - 1n
  F64_VIEW.setBigInt64(0, bits, false)
  return F64_VIEW.getFloat64(0, false)
}

/** Return the largest IEEE-754 float64 strictly less than `x` (handles `-0`, `+0`, infinities, NaN). */
export const nextDown = (x: number): number => {
  if (Number.isNaN(x) || x === Number.NEGATIVE_INFINITY) return x
  if (x === 0) return -Number.MIN_VALUE
  F64_VIEW.setFloat64(0, x, false)
  let bits = F64_VIEW.getBigInt64(0, false)
  bits = x > 0 ? bits - 1n : bits + 1n
  F64_VIEW.setBigInt64(0, bits, false)
  return F64_VIEW.getFloat64(0, false)
}

/** Construct a validated closed interval `[lo, hi]`. */
export const interval = (lo: number, hi: number): Interval => {
  if (Number.isNaN(lo) || Number.isNaN(hi)) return { lo: Number.NaN, hi: Number.NaN }
  return lo <= hi ? { lo, hi } : { lo: hi, hi: lo }
}

/** Point interval `[x, x]`. */
export const pointInterval = (x: number): Interval => ({ lo: x, hi: x })

/** Return true if interval bounds are both finite and ordered. */
export const isFiniteInterval = (a: Interval): boolean => Number.isFinite(a.lo) && Number.isFinite(a.hi) && a.lo <= a.hi

/** Outward-rounded interval addition. */
export const intervalAdd = (a: Interval, b: Interval): Interval => ({
  lo: nextDown(a.lo + b.lo),
  hi: nextUp(a.hi + b.hi),
})

/** Outward-rounded interval subtraction. */
export const intervalSub = (a: Interval, b: Interval): Interval => ({
  lo: nextDown(a.lo - b.hi),
  hi: nextUp(a.hi - b.lo),
})

const safeMul = (a: number, b: number): number => {
  if ((a === 0 && !Number.isFinite(b)) || (b === 0 && !Number.isFinite(a))) return Number.NaN
  return a * b
}

/** Outward-rounded interval multiplication. */
export const intervalMul = (a: Interval, b: Interval): Interval => {
  if (Number.isNaN(a.lo) || Number.isNaN(a.hi) || Number.isNaN(b.lo) || Number.isNaN(b.hi)) {
    return { lo: Number.NaN, hi: Number.NaN }
  }
  const p1 = safeMul(a.lo, b.lo)
  const p2 = safeMul(a.lo, b.hi)
  const p3 = safeMul(a.hi, b.lo)
  const p4 = safeMul(a.hi, b.hi)
  if (Number.isNaN(p1) || Number.isNaN(p2) || Number.isNaN(p3) || Number.isNaN(p4)) {
    return { lo: Number.NEGATIVE_INFINITY, hi: Number.POSITIVE_INFINITY }
  }
  return {
    lo: nextDown(Math.min(p1, p2, p3, p4)),
    hi: nextUp(Math.max(p1, p2, p3, p4)),
  }
}

/** Outward-rounded interval division (returns `[-Infinity, +Infinity]` when divisor contains 0). */
export const intervalDiv = (a: Interval, b: Interval): Interval => {
  if (!(a.lo <= a.hi && b.lo <= b.hi) || (b.lo <= 0 && b.hi >= 0)) return { lo: Number.NEGATIVE_INFINITY, hi: Number.POSITIVE_INFINITY }
  const q1 = a.lo / b.lo
  const q2 = a.lo / b.hi
  const q3 = a.hi / b.lo
  const q4 = a.hi / b.hi
  if ([q1, q2, q3, q4].some(Number.isNaN)) return { lo: -Infinity, hi: Infinity }
  return {
    lo: nextDown(Math.min(q1, q2, q3, q4)),
    hi: nextUp(Math.max(q1, q2, q3, q4)),
  }
}

/** Outward-rounded scalar multiplication. */
export const intervalScale = (a: Interval, k: number): Interval => intervalMul(a, pointInterval(k))

/** Clamp an interval into `[min, max]`. */
export const intervalClamp = (a: Interval, min: number, max: number): Interval => ({
  lo: Math.max(min, Math.min(max, a.lo)),
  hi: Math.max(min, Math.min(max, a.hi)),
})

const dyadic = (value: number): { readonly significand: bigint; readonly power: bigint } => {
  F64_VIEW.setFloat64(0, value, false)
  const bits = F64_VIEW.getBigUint64(0, false)
  const exponent = (bits >> 52n) & 0x7ffn
  const fraction = bits & 0xfffffffffffffn
  return exponent === 0n ? { significand: fraction, power: -1074n } : { significand: fraction | 0x10000000000000n, power: exponent - 1075n }
}

const compareSquare = (candidate: number, target: ReturnType<typeof dyadic>): number => {
  const value = dyadic(candidate)
  const square = value.significand * value.significand
  const shift = value.power * 2n - target.power
  const left = shift >= 0n ? square << shift : square
  const right = shift >= 0n ? target.significand : target.significand << -shift
  return left === right ? 0 : left < right ? -1 : 1
}

const numberAt = (bits: bigint): number => {
  F64_VIEW.setBigUint64(0, bits, false)
  return F64_VIEW.getFloat64(0, false)
}

const rootBounds = (value: number): Interval => {
  if (value === 0 || !Number.isFinite(value)) return pointInterval(value)
  const target = dyadic(value)
  const estimate = Math.sqrt(value)
  if (estimate > 0 && Number.isFinite(estimate)) {
    const relation = compareSquare(estimate, target)
    if (relation === 0) return pointInterval(estimate)
    const lo = relation < 0 ? estimate : nextDown(estimate)
    const hi = relation > 0 ? estimate : nextUp(estimate)
    if (Number.isFinite(hi) && compareSquare(lo, target) <= 0 && compareSquare(hi, target) >= 0) return { lo, hi }
  }

  // Search the ordered positive float encodings if the estimate did not bracket the root.
  let lower = 0n
  let upper = 0x7fefffffffffffffn
  while (upper - lower > 1n) {
    const mid = (upper + lower) >> 1n
    if (compareSquare(numberAt(mid), target) <= 0) lower = mid
    else upper = mid
  }
  return { lo: numberAt(lower), hi: numberAt(upper) }
}

/** Square-root enclosure checked by exact comparisons of binary64 endpoints. */
export const intervalSqrt = (a: Interval): Interval => ({
  lo: rootBounds(Math.max(0, a.lo)).lo,
  hi: rootBounds(Math.max(0, a.hi)).hi,
})

const positiveProduct = (a: Interval, b: Interval): Interval => {
  const lo = a.lo * b.lo
  const hi = a.hi * b.hi
  return {
    lo: Number.isNaN(lo) ? 0 : Math.max(0, nextDown(lo)),
    hi: Number.isNaN(hi) ? Infinity : nextUp(hi),
  }
}

const powerBounds = (base: number, exponent: number): Interval => {
  if (base === 0 || base === 1 || !Number.isFinite(base)) return pointInterval(base)
  const integral = Math.floor(exponent)
  let power = BigInt(integral)
  let fraction = exponent - integral
  let factor = pointInterval(base)
  let result = pointInterval(1)

  // The integer part uses binary exponentiation. The fractional part reads the
  // exact binary digits of the exponent using successive square roots.
  while (power > 0n) {
    if ((power & 1n) !== 0n) result = positiveProduct(result, factor)
    power >>= 1n
    if (power > 0n) factor = positiveProduct(factor, factor)
  }
  factor = pointInterval(base)
  while (fraction > 0) {
    factor = intervalSqrt(factor)
    fraction *= 2
    if (fraction >= 1) {
      result = positiveProduct(result, factor)
      fraction -= 1
    }
  }
  return result
}

/** Enclose `x^p` for a nonnegative interval and a finite positive binary64 exponent. */
export const intervalPowNonNeg = (a: Interval, p: number): Interval => {
  if (!Number.isFinite(p) || p <= 0) return pointInterval(Number.NaN)
  return {
    lo: powerBounds(Math.max(0, a.lo), p).lo,
    hi: powerBounds(Math.max(0, a.hi), p).hi,
  }
}

/** Outward-rounded product of a list of non-negative intervals (e.g., ancestor opacity chain). */
export const intervalProduct = (items: readonly Interval[]): Interval => {
  let acc = pointInterval(1)
  for (const item of items) acc = intervalMul(acc, item)
  return acc
}

/** Hull (smallest enclosing interval) of two intervals. */
export const intervalHull = (a: Interval, b: Interval): Interval => ({
  lo: Math.min(a.lo, b.lo),
  hi: Math.max(a.hi, b.hi),
})

/** Absolute difference range `{ |x - y| : x in a, y in b }`. */
export const intervalAbsDiff = (a: Interval, b: Interval): Interval => {
  const diff = intervalSub(a, b)
  if (diff.lo >= 0) return diff
  if (diff.hi <= 0) return { lo: -diff.hi, hi: -diff.lo }
  return { lo: 0, hi: Math.max(-diff.lo, diff.hi) }
}
