// lemmascript-exempt(io-adapter): Continuous-time Difference Bound Matrix (DBM) engine with M-extrapolation (c_max normalization).
import { isBoundLessOrEqual } from "./rules"
import type { ClockConstraint } from "./types"

/** One DBM constraint cell `x_i - x_j ≺ value` (`strict=true` means `<`, `false` means `<=`). */
export interface Bound {
  readonly v: number
  readonly strict: boolean
}

/** Square `(n+1) x (n+1)` DBM over reference clock `0` and user clocks `1..n`. */
export interface Dbm {
  readonly size: number
  readonly values: Float64Array
  readonly strict: Uint8Array
}

export const INF_BOUND: Bound = { v: Number.POSITIVE_INFINITY, strict: true }

const idx = (size: number, i: number, j: number): number => i * size + j

export const getBound = (dbm: Dbm, i: number, j: number): Bound => {
  const k = idx(dbm.size, i, j)
  return { v: dbm.values[k] ?? Number.POSITIVE_INFINITY, strict: (dbm.strict[k] ?? 1) === 1 }
}

export const setBound = (dbm: Dbm, i: number, j: number, bound: Bound): void => {
  const k = idx(dbm.size, i, j)
  dbm.values[k] = bound.v
  dbm.strict[k] = bound.strict ? 1 : 0
}

export const cloneDbm = (dbm: Dbm): Dbm => ({
  size: dbm.size,
  values: new Float64Array(dbm.values),
  strict: new Uint8Array(dbm.strict),
})

const addBound = (a: Bound, b: Bound): Bound => {
  if (!Number.isFinite(a.v) || !Number.isFinite(b.v)) return INF_BOUND
  return { v: a.v + b.v, strict: a.strict || b.strict }
}

const isStrictlyLess = (a: Bound, b: Bound): boolean => a.v < b.v || (a.v === b.v && a.strict && !b.strict)

const tighten = (dbm: Dbm, i: number, j: number, bound: Bound): void => {
  if (isStrictlyLess(bound, getBound(dbm, i, j))) {
    setBound(dbm, i, j, bound)
  }
}

/** Create the initial DBM where all clocks are equal to `0`. */
export const createInitialDbm = (clockCount: number): Dbm => {
  const size = clockCount + 1
  const dbm: Dbm = { size, values: new Float64Array(size * size), strict: new Uint8Array(size * size) }
  return dbm
}

/** Canonicalize a DBM using Floyd-Warshall shortest-path closure. */
export const canonicalizeDbm = (dbm: Dbm): void => {
  const n = dbm.size
  for (let k = 0; k < n; k += 1) {
    for (let i = 0; i < n; i += 1) {
      const ik = getBound(dbm, i, k)
      if (!Number.isFinite(ik.v)) continue
      for (let j = 0; j < n; j += 1) {
        const kj = getBound(dbm, k, j)
        if (!Number.isFinite(kj.v)) continue
        const sum = addBound(ik, kj)
        tighten(dbm, i, j, sum)
      }
    }
  }
}

/** Return true when the DBM represents an empty (unsatisfiable) clock zone. */
export const isDbmEmpty = (dbm: Dbm): boolean => {
  for (let i = 0; i < dbm.size; i += 1) {
    const diag = getBound(dbm, i, i)
    if (diag.v < 0 || (diag.v === 0 && diag.strict)) return true
  }
  return false
}

/** Intersect a DBM with one clock constraint in place (caller canonicalizes). */
export const intersectConstraint = (dbm: Dbm, constraint: ClockConstraint, clockIndex: ReadonlyMap<string, number>): boolean => {
  const ci = clockIndex.get(constraint.clock)
  if (ci === undefined) return false
  const cj = constraint.minusClock !== undefined ? clockIndex.get(constraint.minusClock) : 0
  if (cj === undefined) return false
  const val = constraint.value

  if (constraint.op === "<=") {
    tighten(dbm, ci, cj, { v: val, strict: false })
  } else if (constraint.op === "<") {
    tighten(dbm, ci, cj, { v: val, strict: true })
  } else if (constraint.op === ">=") {
    tighten(dbm, cj, ci, { v: -val, strict: false })
  } else if (constraint.op === ">") {
    tighten(dbm, cj, ci, { v: -val, strict: true })
  } else {
    tighten(dbm, ci, cj, { v: val, strict: false })
    tighten(dbm, cj, ci, { v: -val, strict: false })
  }
  return true
}

/** Let time elapse arbitrarily by removing upper bounds `x_i - x_0 <= ∞`. */
export const delayUpDbm = (dbm: Dbm): void => {
  for (let i = 1; i < dbm.size; i += 1) {
    setBound(dbm, i, 0, INF_BOUND)
  }
  canonicalizeDbm(dbm)
}

/** Reset clock `c` to `0` while keeping relationships among all other clocks intact. */
export const resetClockDbm = (dbm: Dbm, clockIdx: number): void => {
  for (let j = 0; j < dbm.size; j += 1) {
    setBound(dbm, clockIdx, j, getBound(dbm, 0, j))
    setBound(dbm, j, clockIdx, getBound(dbm, j, 0))
  }
  setBound(dbm, clockIdx, clockIdx, { v: 0, strict: false })
}

/** Apply `M`-extrapolation (`c_max` normalization) so the zone graph is guaranteed finite. */
export const extrapolateDbm = (dbm: Dbm, cMax: readonly number[]): void => {
  const n = dbm.size
  for (let i = 0; i < n; i += 1) {
    const mi = cMax[i] ?? 0
    for (let j = 0; j < n; j += 1) {
      if (i === j) continue
      const mj = cMax[j] ?? 0
      const b = getBound(dbm, i, j)
      if (!Number.isFinite(b.v)) continue
      if (b.v > mi) {
        setBound(dbm, i, j, INF_BOUND)
      } else if (b.v < -mj) {
        setBound(dbm, i, j, { v: -mj, strict: true })
      }
    }
  }
  canonicalizeDbm(dbm)
}

/** Return true when zone `a` is completely contained inside zone `b`. */
export const isDbmIncluded = (a: Dbm, b: Dbm): boolean => {
  if (a.size !== b.size) return false
  for (let i = 0; i < a.size; i += 1) {
    for (let j = 0; j < a.size; j += 1) {
      const ba = getBound(a, i, j)
      const bb = getBound(b, i, j)
      if (!isBoundLessOrEqual(ba.v, ba.strict, bb.v, bb.strict)) return false
    }
  }
  return true
}

/** Compute deterministic canonical key for a normalized DBM zone. */
export const dbmKey = (dbm: Dbm): string => {
  const parts: string[] = []
  for (let i = 0; i < dbm.size; i += 1) {
    for (let j = 0; j < dbm.size; j += 1) {
      if (i === j) continue
      const b = getBound(dbm, i, j)
      parts.push(Number.isFinite(b.v) ? `${b.strict ? "<" : "<="}${b.v}` : "inf")
    }
  }
  return parts.join(",")
}

/** Return true when the DBM permits clock `clockIdx` to exceed `maxValue`. */
export const canClockExceed = (dbm: Dbm, clockIdx: number, maxValue: number): boolean => {
  const upper = getBound(dbm, clockIdx, 0)
  if (!Number.isFinite(upper.v)) return true
  return upper.v > maxValue
}
