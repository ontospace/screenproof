// lemmascript-exempt(io-adapter): Portable IEEE-754 outward-rounded interval arithmetic using DataView ULP stepping.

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
  if (b.lo <= 0 && b.hi >= 0) return { lo: Number.NEGATIVE_INFINITY, hi: Number.POSITIVE_INFINITY }
  const q1 = a.lo / b.lo
  const q2 = a.lo / b.hi
  const q3 = a.hi / b.lo
  const q4 = a.hi / b.hi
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

/** Outward-rounded monotonic power `x^p` for non-negative intervals and `p > 0`. */
export const intervalPowNonNeg = (a: Interval, p: number): Interval => {
  const loBase = Math.max(0, a.lo)
  const hiBase = Math.max(0, a.hi)
  const loRaw = Math.pow(loBase, p)
  const hiRaw = Math.pow(hiBase, p)
  // Guard against libm 1-2 ULP inaccuracies in Math.pow by expanding 2 ULPs outward.
  return {
    lo: Math.max(0, nextDown(nextDown(loRaw))),
    hi: nextUp(nextUp(hiRaw)),
  }
}

/** Outward-rounded square root for non-negative intervals. */
export const intervalSqrt = (a: Interval): Interval => ({
  lo: Math.max(0, nextDown(Math.sqrt(Math.max(0, a.lo)))),
  hi: nextUp(Math.sqrt(Math.max(0, a.hi))),
})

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
