// A DBM bound is an exact integer multiple of the smallest positive binary64 value.
// Null cells represent +infinity. All clocks range over the reals between those bounds.
export interface Difference {
  readonly i: number
  readonly j: number
  readonly value: bigint
  readonly strict: boolean
}

interface Bound {
  readonly value: bigint
  readonly strict: boolean
}

export interface ExactZone {
  readonly size: number
  readonly bounds: (Bound | null)[]
}

const ZERO: Bound = { value: 0n, strict: false }
const bits = new DataView(new ArrayBuffer(8))

export const exactBoundValue = (value: number): bigint => {
  bits.setFloat64(0, value, false)
  const raw = bits.getBigUint64(0, false)
  const exponent = (raw >> 52n) & 0x7ffn
  const fraction = raw & 0xfffffffffffffn
  const magnitude = exponent === 0n ? fraction : (fraction | 0x10000000000000n) << (exponent - 1n)
  return value < 0 ? -magnitude : magnitude
}

export const oneTimeUnit = exactBoundValue(1)

export const zeroZone = (size: number): ExactZone => ({ size, bounds: Array<Bound | null>(size * size).fill(ZERO) })

const clone = (zone: ExactZone): ExactZone => ({ size: zone.size, bounds: zone.bounds.slice() })

const at = (zone: ExactZone, i: number, j: number): Bound | null => zone.bounds[i * zone.size + j]!

const put = (zone: ExactZone, i: number, j: number, bound: Bound | null): void => {
  zone.bounds[i * zone.size + j] = bound
}

const tighter = (a: Bound, b: Bound | null): boolean => b === null || a.value < b.value || (a.value === b.value && a.strict && !b.strict)

const add = (a: Bound, b: Bound): Bound => ({ value: a.value + b.value, strict: a.strict || b.strict })

const negative = (bound: Bound): boolean => bound.value < 0n || (bound.value === 0n && bound.strict)

/** Insert one inequality into a closed DBM. Any improved shortest path uses the new edge once. */
export const intersect = (zone: ExactZone, constraint: Difference): ExactZone | undefined => {
  const { i, j } = constraint
  if (!tighter(constraint, at(zone, i, j))) return zone
  const back = at(zone, j, i)
  if (back !== null && negative(add(constraint, back))) return undefined

  const result = clone(zone)
  for (let from = 0; from < zone.size; from += 1) {
    const prefix = at(zone, from, i)
    if (prefix === null) continue
    const via = add(prefix, constraint)
    for (let to = 0; to < zone.size; to += 1) {
      const suffix = at(zone, j, to)
      if (suffix === null) continue
      const candidate = add(via, suffix)
      if (tighter(candidate, at(zone, from, to))) put(result, from, to, candidate)
    }
  }
  return result
}

export const intersectAll = (zone: ExactZone, constraints: readonly Difference[]): ExactZone | undefined => {
  let result: ExactZone | undefined = zone
  for (const constraint of constraints) {
    result = intersect(result, constraint)
    if (result === undefined) return undefined
  }
  return result
}

export const complement = ({ i, j, value, strict }: Difference): Difference => ({ i: j, j: i, value: -value, strict: !strict })

export const delay = (zone: ExactZone): ExactZone => {
  const result = clone(zone)
  for (let i = 1; i < zone.size; i += 1) put(result, i, 0, null)
  return result
}

/** Return nonnegative clock valuations that can reach this zone by delaying. */
export const inverseDelay = (zone: ExactZone): ExactZone => {
  const result = clone(zone)
  // All pairwise differences remain valid, so they can impose positive lower bounds.
  for (let j = 1; j < zone.size; j += 1) {
    let lower: Bound = ZERO
    for (let i = 1; i < zone.size; i += 1) {
      const bound = at(zone, i, j)
      if (bound !== null && tighter(bound, lower)) lower = bound
    }
    put(result, 0, j, lower)
  }
  return result
}

export const reset = (zone: ExactZone, clocks: ReadonlySet<number>): ExactZone => {
  if (clocks.size === 0) return zone
  const result = clone(zone)
  for (let i = 0; i < zone.size; i += 1) {
    for (let j = 0; j < zone.size; j += 1) {
      put(result, i, j, at(zone, clocks.has(i) ? 0 : i, clocks.has(j) ? 0 : j))
    }
  }
  return result
}

/** Extra_M weakens bounds while remaining inside the region closure of the original zone. */
export const extrapolate = (zone: ExactZone, maxima: readonly bigint[]): ExactZone => {
  const result = clone(zone)
  let changed = false
  for (let i = 0; i < zone.size; i += 1) {
    for (let j = 0; j < zone.size; j += 1) {
      const bound = at(zone, i, j)
      if (bound === null || i === j) continue
      if (bound.value > maxima[i]!) {
        put(result, i, j, null)
        changed = true
      } else if (bound.value < -maxima[j]!) {
        put(result, i, j, { value: -maxima[j]!, strict: true })
        changed = true
      }
    }
  }
  if (!changed) return zone
  for (let k = 0; k < zone.size; k += 1) {
    for (let i = 0; i < zone.size; i += 1) {
      const left = at(result, i, k)
      if (left === null) continue
      for (let j = 0; j < zone.size; j += 1) {
        const right = at(result, k, j)
        if (right === null) continue
        const candidate = add(left, right)
        if (tighter(candidate, at(result, i, j))) put(result, i, j, candidate)
      }
    }
  }
  return result
}

export const zoneKey = (zone: ExactZone): string => zone.bounds.map((b) => (b === null ? "_" : `${b.strict ? "<" : "="}${b.value.toString(16)}`)).join(",")

export const canExceed = (zone: ExactZone, clock: number, limit: bigint): boolean => {
  const upper = at(zone, clock, 0)
  return upper === null || upper.value > limit
}

export const hasUnboundedDelay = (zone: ExactZone): boolean => {
  for (let i = 1; i < zone.size; i += 1) {
    if (at(zone, i, 0) !== null) return false
  }
  return true
}

/** Partition the part of `source` outside `excluded` using the first failed DBM constraint. */
export const subtract = (source: ExactZone, excluded: ExactZone): ExactZone[] => {
  const remainder: ExactZone[] = []
  let inside: ExactZone | undefined = source
  for (let i = 0; i < excluded.size; i += 1) {
    for (let j = 0; j < excluded.size; j += 1) {
      const bound = at(excluded, i, j)
      if (i === j || bound === null) continue
      const condition = { i, j, ...bound }
      const outside = intersect(inside, complement(condition))
      if (outside !== undefined) remainder.push(outside)
      inside = intersect(inside, condition)
      if (inside === undefined) return remainder
    }
  }
  return remainder
}

/** Produce an exact valuation for a nonempty zone. A strict edge becomes one unit
 * tighter after scaling by n+1, so a simple cycle with positive weight stays positive.
 */
export const sampleZone = (zone: ExactZone): string[] => {
  const factor = BigInt(zone.size + 1)
  const values = Array<bigint>(zone.size).fill(0n)
  for (let pass = 0; pass < zone.size; pass += 1) {
    let changed = false
    for (let i = 0; i < zone.size; i += 1) {
      for (let j = 0; j < zone.size; j += 1) {
        const bound = at(zone, i, j)
        if (bound === null) continue
        const limit = values[j]! + bound.value * factor - (bound.strict ? 1n : 0n)
        if (limit >= values[i]!) continue
        values[i] = limit
        changed = true
      }
    }
    if (!changed) break
  }
  const denom = factor * oneTimeUnit
  return values.slice(1).map((value) => {
    const num = value - values[0]!
    let a = denom
    let b = num
    while (b !== 0n) [a, b] = [b, a % b]
    return a === denom ? String(num / a) : `${num / a}/${denom / a}`
  })
}
