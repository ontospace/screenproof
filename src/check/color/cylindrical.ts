import { interval, intervalAdd, intervalClamp, intervalDiv, intervalHull, intervalMul, intervalScale, intervalSub, pointInterval, type Interval } from "../layout/interval"
import { decimal } from "./power"

export type Channel = { readonly bounds: Interval; readonly scale: number }

export const unitInterval = ({ bounds, scale }: Channel): Interval => {
  if (bounds.hi <= 0) return pointInterval(0)
  if (bounds.lo >= scale) return pointInterval(1)
  return intervalClamp(scale === 1 ? bounds : intervalDiv(bounds, pointInterval(scale)), 0, 1)
}

const less = (a: Interval, b: Interval): Interval => interval(Math.min(a.lo, b.lo), Math.min(a.hi, b.hi))
const one = pointInterval(1)

const modulo = (bounds: Interval, period: number): readonly Interval[] => {
  if (!Number.isFinite(period) || period <= 0) throw new RangeError("A hue period must be finite and positive.")
  const left = Math.floor(bounds.lo / period)
  const right = Math.floor(bounds.hi / period)
  if (!Number.isSafeInteger(left - 1) || !Number.isSafeInteger(right + 2) || right - left > 2) return [interval(0, period)]
  const result: Interval[] = []
  // Floor is only a branch selector. Comparing with exact integer endpoints
  // includes both periods when the rounded division lies at a boundary.
  for (let cell = left - 1; cell <= right + 1; cell += 1) {
    const begin = cell * period
    const end = begin + period
    if (!Number.isSafeInteger(begin) || !Number.isSafeInteger(end)) return [interval(0, period)]
    if (bounds.lo > end || bounds.hi < begin) continue
    result.push(intervalClamp(intervalSub(interval(Math.max(begin, bounds.lo), Math.min(end, bounds.hi)), pointInterval(begin)), 0, period))
  }
  return result
}

/** A hue angle in degrees, reduced to one turn. */
export const hueDegrees = (amount: Interval, unit: string): readonly Interval[] => modulo(unboundedDegrees(amount, unit), 360)

const unboundedDegrees = (amount: Interval, unit: string): Interval => {
  if (unit === "grad") return intervalMul(amount, decimal(0.9))
  if (unit === "turn") return intervalScale(amount, 360)
  return unit === "rad" ? intervalDiv(intervalScale(amount, 180), decimal(Math.PI)) : amount
}

const subtractFromOne = (input: Interval): Interval => {
  if (input.lo === input.hi && (input.lo === 0 || input.lo === 1)) return pointInterval(1 - input.lo)
  return intervalSub(one, input)
}

const convertHsl = (angles: readonly Interval[], s: Interval, l: Interval): readonly Interval[] => {
  if (s.hi === 0 || l.hi === 0 || l.lo === 1) return [l, l, l]
  const a = intervalMul(s, less(l, subtractFromOne(l)))
  return [0, 8, 4].map((n) => {
    const outputs: Interval[] = []
    for (const angle of angles) {
      const step = intervalAdd(pointInterval(n), intervalDiv(angle, pointInterval(30)))
      for (const k of modulo(step, 12)) {
        const left = intervalSub(k, pointInterval(3))
        const right = intervalSub(pointInterval(9), k)
        const shape = intervalClamp(less(left, right), -1, 1)
        outputs.push(intervalClamp(intervalSub(l, intervalMul(a, shape)), 0, 1))
      }
    }
    return outputs.reduce(intervalHull)
  })
}

const convertHwb = (angles: readonly Interval[], w: Interval, b: Interval): readonly Interval[] => {
  const chromatic = convertHsl(angles, one, pointInterval(0.5))
  const sum = intervalAdd(w, b)
  if (sum.hi <= 0) return chromatic
  const gray = sum.hi >= 1 ? intervalClamp(intervalDiv(w, interval(Math.max(1, sum.lo), sum.hi)), 0, 1) : undefined
  if (sum.lo >= 1 && gray !== undefined) return [gray, gray, gray]
  const scale = intervalClamp(intervalSub(one, sum), 0, 1)
  return chromatic.map((channel) => {
    const low = intervalClamp(intervalAdd(intervalMul(channel, scale), w), 0, 1)
    return gray === undefined ? low : intervalHull(low, gray)
  })
}

/** Convert validated hsl() or hwb() components to sRGB. The result is undefined when they may need gamut mapping. */
export const cylindricalChannels = (model: "hsl" | "hwb", angles: readonly Interval[], first: Channel, second: Channel): readonly Interval[] | undefined => {
  if (model === "hsl" && (first.bounds.hi > 100 || second.bounds.lo < 0 || second.bounds.hi > 100)) return undefined
  const [a, b] = [unitInterval(first), unitInterval(second)]
  return model === "hwb" ? convertHwb(angles, a, b) : convertHsl(angles, a, b)
}
