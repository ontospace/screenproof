// Outward-rounded OKLab to sRGB conversion with the CSS Color 4 matrices.
import { interval, intervalAdd, intervalClamp, intervalHull, intervalMul, intervalSub, pointInterval, type Interval } from "../layout/interval"
import { decimal, rationalPower } from "./power"

const weighted = (weights: readonly number[], terms: readonly Interval[]): Interval =>
  weights.map((weight, index) => intervalMul(decimal(weight), terms[index]!)).reduce(intervalAdd)

const cube = (value: Interval): Interval =>
  interval(
    intervalMul(intervalMul(pointInterval(value.lo), pointInterval(value.lo)), pointInterval(value.lo)).lo,
    intervalMul(intervalMul(pointInterval(value.hi), pointInterval(value.hi)), pointInterval(value.hi)).hi
  )

/** The sRGB transfer function on a channel in [0, 1]. Both branches apply near the threshold. */
const encode = (linear: Interval): Interval => {
  const branches: Interval[] = []
  if (linear.lo <= 0.0031309) branches.push(intervalMul(interval(linear.lo, Math.min(linear.hi, 0.0031309)), decimal(12.92)))
  if (linear.hi >= 0.0031308) branches.push(intervalSub(intervalMul(decimal(1.055), rationalPower(interval(Math.max(linear.lo, 0.0031308), linear.hi), 5, 12)), decimal(0.055)))
  return branches.reduce(intervalHull)
}

/** Browsers use matrices with different rounding, which moves a channel by less than this margin. */
const matrixMargin = 1e-5
const widened = (value: Interval): Interval => intervalClamp(interval(value.lo - matrixMargin, value.hi + matrixMargin), 0, 1)

/** Opponent axes of a chroma and a hue in degrees. Sine and cosine change by at most the change in angle. */
export const polar = (chroma: Interval, degrees: Interval): readonly [Interval, Interval] => {
  if (chroma.lo === 0 && chroma.hi === 0) return [chroma, chroma]
  const center = ((degrees.lo + degrees.hi) / 2) * (Math.PI / 180)
  const radius = ((degrees.hi - degrees.lo) / 2) * (Math.PI / 180) * (1 + 1e-12) + 1e-12
  const around = (value: number): Interval => intervalClamp(interval(value - radius, value + radius), -1, 1)
  return [intervalMul(chroma, around(Math.cos(center))), intervalMul(chroma, around(Math.sin(center)))]
}

/** sRGB channels, or undefined when the color can lie outside the sRGB gamut. */
export const oklabChannels = (lightness: Interval, a: Interval, b: Interval): readonly Interval[] | undefined => {
  if (lightness.lo >= 1) return Array<Interval>(3).fill(pointInterval(1))
  if (lightness.hi <= 0) return Array<Interval>(3).fill(pointInterval(0))
  if (a.lo === 0 && a.hi === 0 && b.lo === 0 && b.hi === 0) return Array<Interval>(3).fill(widened(encode(cube(intervalClamp(lightness, 0, 1)))))
  const lms = [
    [0.3963377773761749, 0.2158037573099136],
    [-0.1055613458156586, -0.0638541728258133],
    [-0.0894841775298119, -1.2914855480194092],
  ].map((weights) => cube(intervalAdd(lightness, weighted(weights, [a, b]))))
  const linear = [
    [4.0767416621, -3.3077115913, 0.2309699292],
    [-1.2684380046, 2.6097574011, -0.3413193965],
    [-0.0041960863, -0.7034186147, 1.707614701],
  ].map((weights) => weighted(weights, lms))
  return linear.some(({ lo, hi }) => lo < 0 || hi > 1) ? undefined : linear.map((channel) => widened(encode(channel)))
}
