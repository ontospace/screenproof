// Continuous-time Difference Bound Matrix (DBM) engine with M-extrapolation (c_max normalization).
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

// Use exact integer offsets and require storage for every pair. Checking
// only the final offset would let column n alias column 0 in the next row.
const cells = (size: number): number => {
  if (!Number.isSafeInteger(size) || size < 1 || !Number.isSafeInteger(size * size * Float64Array.BYTES_PER_ELEMENT)) throw new RangeError("Invalid DBM dimension")
  return size * size
}

const dimension = (dbm: Dbm): number => {
  const size = dbm.size
  const count = cells(size)
  if (dbm.values.length !== count || dbm.strict.length !== count) throw new RangeError("DBM backing arrays must match the square dimension")
  return size
}

const validClock = (size: number, index: number) => Number.isInteger(index) && index >= 0 && index < size
const idx = (size: number, i: number, j: number): number => {
  if (!validClock(size, i) || !validClock(size, j)) throw new RangeError("Clock index outside DBM")
  return i * size + j
}

export const getBound = (dbm: Dbm, i: number, j: number): Bound => {
  const k = idx(dimension(dbm), i, j)
  return { v: dbm.values[k] ?? Number.POSITIVE_INFINITY, strict: (dbm.strict[k] ?? 1) === 1 }
}

export const setBound = (dbm: Dbm, i: number, j: number, bound: Bound): void => {
  const k = idx(dimension(dbm), i, j)
  if (Number.isNaN(bound.v) || bound.v === Number.NEGATIVE_INFINITY) throw new RangeError("Invalid DBM bound")
  dbm.values[k] = bound.v
  dbm.strict[k] = bound.strict ? 1 : 0
}

export const cloneDbm = (dbm: Dbm): Dbm => ({
  size: dimension(dbm),
  values: new Float64Array(dbm.values),
  strict: new Uint8Array(dbm.strict),
})

const tighten = (dbm: Dbm, i: number, j: number, v: number, strict: number): void => {
  const k = idx(dbm.size, i, j)
  const curV = dbm.values[k]!
  if (v < curV || (v === curV && strict === 1 && dbm.strict[k]! === 0)) {
    dbm.values[k] = v
    dbm.strict[k] = strict
  }
}

/** Create the initial DBM where all clocks are equal to `0`. */
export const createInitialDbm = (clockCount: number): Dbm => {
  if (!Number.isSafeInteger(clockCount) || clockCount < 0) throw new RangeError("Invalid clock count")
  const size = clockCount + 1
  const count = cells(size)
  return { size, values: new Float64Array(count), strict: new Uint8Array(count) }
}

/** Canonicalize a DBM using Floyd-Warshall shortest-path closure (allocation-free). */
export const canonicalizeDbm = (dbm: Dbm): void => {
  const n = dimension(dbm)
  const vals = dbm.values
  const str = dbm.strict
  for (let k = 0; k < n; k += 1) {
    const kn = k * n
    for (let i = 0; i < n; i += 1) {
      const rowI = i * n
      const ikIdx = rowI + k
      const ikv = vals[ikIdx]!
      if (!Number.isFinite(ikv)) continue
      const iks = str[ikIdx]!
      for (let j = 0; j < n; j += 1) {
        const kjIdx = kn + j
        const kjv = vals[kjIdx]!
        if (!Number.isFinite(kjv)) continue
        const sumV = ikv + kjv
        const sumS = iks | str[kjIdx]!
        const ijIdx = rowI + j
        const curV = vals[ijIdx]!
        if (sumV < curV || (sumV === curV && sumS === 1 && str[ijIdx]! === 0)) {
          vals[ijIdx] = sumV
          str[ijIdx] = sumS
        }
      }
    }
  }
}

/** Return true when the DBM represents an empty (unsatisfiable) clock zone. */
export const isDbmEmpty = (dbm: Dbm): boolean => {
  const n = dimension(dbm)
  const vals = dbm.values
  const str = dbm.strict
  for (let i = 0; i < n; i += 1) {
    const d = i * n + i
    const v = vals[d]!
    if (v < 0 || (v === 0 && str[d]! === 1)) return true
  }
  return false
}

/** Intersect a DBM with one clock constraint in place (caller canonicalizes). */
export const intersectConstraint = (dbm: Dbm, constraint: ClockConstraint, clockIndex: ReadonlyMap<string, number>): boolean => {
  const ci = clockIndex.get(constraint.clock)
  if (ci === undefined) return false
  const cj = constraint.minusClock !== undefined ? clockIndex.get(constraint.minusClock) : 0
  if (cj === undefined) return false
  const n = dimension(dbm)
  if (!validClock(n, ci) || ci === 0 || !validClock(n, cj) || (constraint.minusClock !== undefined && cj === 0)) return false
  const val = constraint.value
  if (!Number.isFinite(val)) return false

  if (constraint.op === "<=") {
    tighten(dbm, ci, cj, val, 0)
  } else if (constraint.op === "<") {
    tighten(dbm, ci, cj, val, 1)
  } else if (constraint.op === ">=") {
    tighten(dbm, cj, ci, -val, 0)
  } else if (constraint.op === ">") {
    tighten(dbm, cj, ci, -val, 1)
  } else if (constraint.op === "==") {
    tighten(dbm, ci, cj, val, 0)
    tighten(dbm, cj, ci, -val, 0)
  } else return false
  return true
}

/** Let time elapse arbitrarily by removing upper bounds `x_i - x_0 <= ∞` (preserves canonical form). */
export const delayUpDbm = (dbm: Dbm): void => {
  const n = dimension(dbm)
  const vals = dbm.values
  const str = dbm.strict
  for (let i = 1; i < n; i += 1) {
    const k = i * n
    vals[k] = Number.POSITIVE_INFINITY
    str[k] = 1
  }
}

/** Reset clock `c` to `0` while keeping relationships among all other clocks intact (preserves canonical form). */
export const resetClockDbm = (dbm: Dbm, clockIdx: number): void => {
  const n = dimension(dbm)
  const vals = dbm.values
  const str = dbm.strict
  const cRow = idx(n, clockIdx, 0)
  for (let j = 0; j < n; j += 1) {
    const jc = j * n + clockIdx
    const j0 = j * n
    vals[cRow + j] = vals[j]!
    str[cRow + j] = str[j]!
    vals[jc] = vals[j0]!
    str[jc] = str[j0]!
  }
  vals[cRow + clockIdx] = 0
  str[cRow + clockIdx] = 0
}

/** Apply `M`-extrapolation (`c_max` normalization) so the zone graph is guaranteed finite. */
export const extrapolateDbm = (dbm: Dbm, cMax: readonly number[]): void => {
  const n = dimension(dbm)
  const vals = dbm.values
  const str = dbm.strict
  for (const maximum of cMax) if (!Number.isFinite(maximum) || maximum < 0) throw new RangeError("Invalid DBM clock maximum")
  let changed = false
  for (let i = 0; i < n; i += 1) {
    const mi = cMax[i] ?? 0
    const rowI = i * n
    for (let j = 0; j < n; j += 1) {
      if (i === j) continue
      const mj = cMax[j] ?? 0
      const k = rowI + j
      const v = vals[k]!
      if (!Number.isFinite(v)) continue
      if (v > mi) {
        vals[k] = Number.POSITIVE_INFINITY
        str[k] = 1
        changed = true
      } else if (v < -mj) {
        vals[k] = -mj
        str[k] = 1
        changed = true
      }
    }
  }
  if (changed) canonicalizeDbm(dbm)
}

/** Return true when zone `a` is completely contained inside zone `b`. */
export const isDbmIncluded = (a: Dbm, b: Dbm): boolean => {
  if (dimension(a) !== dimension(b)) return false
  const len = a.values.length
  const av = a.values
  const as = a.strict
  const bv = b.values
  const bs = b.strict
  for (let k = 0; k < len; k += 1) {
    if (!isBoundLessOrEqual(av[k]!, as[k]! === 1, bv[k]!, bs[k]! === 1)) return false
  }
  return true
}

/** Compute deterministic canonical key for a normalized DBM zone. */
export const dbmKey = (dbm: Dbm): string => {
  const n = dimension(dbm)
  const vals = dbm.values
  const str = dbm.strict
  const parts: string[] = []
  for (let i = 0; i < n; i += 1) {
    const rowI = i * n
    for (let j = 0; j < n; j += 1) {
      if (i === j) continue
      const k = rowI + j
      const v = vals[k]!
      parts.push(Number.isFinite(v) ? `${str[k]! === 1 ? "<" : "<="}${v}` : "inf")
    }
  }
  return parts.join(",")
}

/** Return true when the DBM permits clock `clockIdx` to exceed `maxValue`. */
export const canClockExceed = (dbm: Dbm, clockIdx: number, maxValue: number): boolean => {
  const v = dbm.values[idx(dimension(dbm), clockIdx, 0)]!
  if (!Number.isFinite(v)) return true
  return v > maxValue
}
