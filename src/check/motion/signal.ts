import { componentValues, cssText, cssWords, isIdent, isSymbol, matchingEnd } from "../../lang/css/tokens"
import { linearizeInterval, parseColor, relativeLuminanceInterval, type ColorInput, type RgbaInterval } from "../color/contrast"
import { cssNamedColor } from "../color/names"
import { decimal } from "../color/power"
import { intervalAdd, intervalDiv, intervalHull, intervalMul, intervalScale, intervalSub, pointInterval, type Interval } from "../layout/interval"
import type { FlashTransition, MotionEdge } from "./timeline"

export interface FlashSignal {
  readonly luminance: Interval
  readonly srgb: readonly [Interval, Interval, Interval]
  readonly linear: readonly [Interval, Interval, Interval]
  readonly identity?: string
  readonly gray: boolean
  readonly nativeSrgb: boolean
}

const exactGray = (color: ColorInput, parsed: RgbaInterval): boolean => {
  const sameBytes = (hex: string): boolean => {
    if (hex.length === 4 || hex.length === 5) return hex[1] === hex[2] && hex[2] === hex[3]
    return hex.slice(1, 3) === hex.slice(3, 5) && hex.slice(3, 5) === hex.slice(5, 7)
  }
  if (typeof color === "string") {
    const raw = color.trim().toLowerCase()
    const hex = raw.startsWith("#") ? raw : cssNamedColor(raw)
    if (hex !== undefined) return sameBytes(hex)
    const tokens = componentValues(raw) ?? []
    if (["rgb", "rgba", "color"].includes(tokens[0]?.value ?? "") && matchingEnd(tokens, 1) === tokens.length - 1) {
      const body = tokens.slice(2, -1).map((token) => (isSymbol(token, ",") ? { ...token, kind: "space" as const, text: " ", value: " " } : token))
      const words = cssWords(body).map(cssText)
      const [first, second, third] = words[0] === "srgb" ? words.slice(1) : words
      if (first !== undefined && first === second && second === third) return true
    }
  }
  return [parsed.r, parsed.g, parsed.b].every((channel) => channel.lo === channel.hi && channel.lo === parsed.r.lo)
}

/** Only legacy color syntax interpolates in sRGB. Relative colors, color-mix(), and OKLab colors use another space. */
const legacyColor = (raw: string): boolean => {
  if (raw.startsWith("#")) return true
  const tokens = componentValues(raw) ?? []
  return ["rgb", "rgba", "hsl", "hsla", "hwb"].includes(tokens[0]?.value ?? "") && !tokens.some((token) => isIdent(token, "none") || isIdent(token, "from"))
}

export const flashSignal = (color: ColorInput | undefined, luminance?: number): FlashSignal | undefined => {
  if (luminance !== undefined) {
    if (!Number.isFinite(luminance) || luminance < 0 || luminance > 1) return undefined
    const range = pointInterval(luminance)
    return { luminance: range, srgb: [range, range, range], linear: [range, range, range], identity: `luminance:${luminance}`, gray: true, nativeSrgb: true }
  }
  if (color === undefined) return undefined
  const parsed = parseColor(color)
  if (!parsed.ok || parsed.value.a.lo < 1) return undefined
  const rgba = parsed.value
  const srgb = [rgba.r, rgba.g, rgba.b] as const
  const linear = [linearizeInterval(rgba.r), linearizeInterval(rgba.g), linearizeInterval(rgba.b)] as const
  const comparable = srgb.every((channel) => channel.lo === channel.hi)
  const raw = typeof color === "string" ? color.trim().toLowerCase() : undefined
  const identity = comparable ? JSON.stringify(srgb.map((channel) => channel.lo)) : raw === undefined ? undefined : (cssNamedColor(raw) ?? raw)
  const nativeSrgb = raw === undefined || cssNamedColor(raw) !== undefined || legacyColor(raw)
  return { srgb, linear, luminance: relativeLuminanceInterval(rgba), gray: exactGray(color, rgba), nativeSrgb, ...(identity === undefined ? {} : { identity }) }
}

const same = (a: FlashSignal, b: FlashSignal): boolean => a.identity !== undefined && a.identity === b.identity
const pointSame = (a: Interval, b: Interval): boolean => a.lo === a.hi && b.lo === b.hi && a.lo === b.lo
const stable = (signals: readonly FlashSignal[]): boolean => signals.length > 0 && signals.every((signal) => same(signal, signals[0]!))

const transitionSign = (from: Interval, to: Interval): -1 | 1 | undefined => {
  if (to.lo >= from.hi) return 1
  if (to.hi <= from.lo) return -1
  return undefined
}

const physicalDirection = (edge: MotionEdge<FlashSignal>): -1 | 1 | undefined => {
  const luminance = transitionSign(edge.from.luminance, edge.to.luminance)
  if (edge.discrete) return luminance
  if (!edge.from.nativeSrgb || !edge.to.nativeSrgb) return undefined
  // sRGB interpolation and the WCAG transfer curve are monotone channel by
  // channel. A common direction precludes an interior luminance turning point.
  const channels = edge.from.srgb
    .map((channel, index) => ({ channel, next: edge.to.srgb[index]! }))
    .filter(({ channel, next }) => !pointSame(channel, next))
    .map(({ channel, next }) => transitionSign(channel, next))
  return channels.length > 0 && channels.every((direction) => direction === channels[0]) ? channels[0] : undefined
}

const darkThreshold = decimal(0.8)
const luminanceThreshold = decimal(0.1)

const general = (edge: MotionEdge<FlashSignal>, monotone: boolean): FlashTransition => {
  const { from, to, start, end } = edge
  const delta = intervalSub(to.luminance, from.luminance)
  const low = Math.min(to.luminance.lo, from.luminance.lo)
  const high = Math.min(to.luminance.hi, from.luminance.hi)
  const possible = !monotone || (low < darkThreshold.hi && Math.max(delta.hi, -delta.lo) >= luminanceThreshold.lo)
  let direction: FlashTransition["direction"]
  if (monotone && high < darkThreshold.lo) {
    if (delta.lo >= luminanceThreshold.hi) direction = 1
    else if (delta.hi <= -luminanceThreshold.hi) direction = -1
  }
  return { start, end, possible, complete: edge.complete && direction !== undefined, ...(direction === undefined ? {} : { direction }) }
}

const rangeOf = (signal: FlashSignal, other: FlashSignal): Interval =>
  relativeLuminanceInterval({
    r: intervalHull(signal.srgb[0], other.srgb[0]),
    g: intervalHull(signal.srgb[1], other.srgb[1]),
    b: intervalHull(signal.srgb[2], other.srgb[2]),
    a: pointInterval(1),
  })

const luminanceSafe = (signals: readonly FlashSignal[], discrete: boolean): boolean => {
  if (stable(signals)) return true
  let bounds = signals.map((signal) => signal.luminance).reduce(intervalHull, { lo: Infinity, hi: -Infinity })
  if (!discrete) for (let i = 1; i < signals.length; i += 1) bounds = intervalHull(bounds, rangeOf(signals[i - 1]!, signals[i]!))
  return bounds.lo >= darkThreshold.hi || intervalSub(pointInterval(bounds.hi), pointInterval(bounds.lo)).hi < luminanceThreshold.lo
}

const saturatedRed = (linear: FlashSignal["linear"]): true | false | undefined => {
  const [r, g, b] = linear
  if (r.hi <= 0) return false
  const other = intervalScale(intervalAdd(g, b), 4)
  if (r.hi < other.lo) return false
  if (r.lo > 0 && r.lo >= other.hi) return true
  return undefined
}

const noRedBetween = (first: FlashSignal, last: FlashSignal): boolean => {
  if (first.gray && last.gray) return true
  const r = intervalHull(first.linear[0], last.linear[0])
  const g = intervalHull(first.linear[1], last.linear[1])
  const b = intervalHull(first.linear[2], last.linear[2])
  return saturatedRed([r, g, b]) === false
}

const guardedCoefficient = (n: number): Interval => {
  const uncertainty = decimal(2e-15)
  return intervalAdd(decimal(n), { lo: -uncertainty.hi, hi: uncertainty.hi })
}

// Linear sRGB to D65 XYZ, enclosing the CSS Color rational matrix entries.
const xyzMatrix = [
  [0.4123907992659595, 0.357584339383878, 0.1804807884018343],
  [0.2126390058715104, 0.715168678767756, 0.0721923153607337],
  [0.01933081871559185, 0.119194779794626, 0.9505321522496607],
].map((row) => row.map(guardedCoefficient))

const ucs = (signal: FlashSignal): readonly [Interval, Interval] | undefined => {
  const [x, y, z] = xyzMatrix.map((row) => row.reduce((sum, coefficient, index) => intervalAdd(sum, intervalMul(coefficient, signal.linear[index]!)), pointInterval(0)))
  const denominator = intervalAdd(intervalAdd(x!, intervalScale(y!, 15)), intervalScale(z!, 3))
  if (denominator.lo <= 0) return undefined
  return [intervalDiv(intervalScale(x!, 4), denominator), intervalDiv(intervalScale(y!, 9), denominator)]
}

const square = (range: Interval): Interval => {
  const largest = Math.max(Math.abs(range.lo), Math.abs(range.hi))
  const smallest = range.lo <= 0 && range.hi >= 0 ? 0 : Math.min(Math.abs(range.lo), Math.abs(range.hi))
  return { lo: intervalMul(pointInterval(smallest), pointInterval(smallest)).lo, hi: intervalMul(pointInterval(largest), pointInterval(largest)).hi }
}

const redDistanceSquared = decimal(0.04)

const red = (edge: MotionEdge<FlashSignal>): FlashTransition => {
  const { from, to, start, end } = edge
  const left = saturatedRed(from.linear)
  const right = saturatedRed(to.linear)
  const evidence = { start, end, complete: false, possible: false }
  if (left === false && right === false) return evidence
  const a = ucs(from)
  const b = ucs(to)
  if (a === undefined || b === undefined) return { ...evidence, possible: true }
  const gap = intervalAdd(square(intervalSub(a[0], b[0])), square(intervalSub(a[1], b[1])))
  const possible = gap.hi > redDistanceSquared.lo
  const observed = (left === true || right === true) && gap.lo > redDistanceSquared.hi
  return {
    start,
    end,
    possible,
    complete: edge.complete && observed,
    ...(from.identity === undefined ? {} : { from: from.identity }),
    ...(to.identity === undefined ? {} : { to: to.identity }),
  }
}

interface SignalEdge extends MotionEdge<FlashSignal> {
  readonly sign?: -1 | 1
}

const mergedGeneralEdges = (edges: readonly SignalEdge[]): readonly SignalEdge[] => {
  const runs: SignalEdge[] = []
  for (const edge of edges) {
    const previous = runs.at(-1)
    if (edge.sign !== undefined && previous?.sign === edge.sign && same(previous.to, edge.from)) {
      runs[runs.length - 1] = { ...edge, from: previous.from, start: previous.start, complete: previous.complete && edge.complete }
    } else runs.push(edge)
  }
  return runs
}

export const measureSignals = (
  edges: readonly MotionEdge<FlashSignal>[],
  signals: readonly FlashSignal[],
  discrete: boolean,
  boundedPaint: boolean
): {
  readonly general: readonly FlashTransition[]
  readonly red: readonly FlashTransition[]
  readonly generalIncomplete: boolean
  readonly redIncomplete: boolean
} => {
  const allEdges = edges.filter((edge) => !same(edge.from, edge.to))
  const significant = allEdges.map((edge): SignalEdge => {
    const sign = physicalDirection(edge)
    return sign === undefined ? edge : { ...edge, sign }
  })
  const native = discrete || signals.every((signal) => signal.nativeSrgb)
  const globalGeneralSafe = stable(signals) || (native && luminanceSafe(signals, discrete))
  const generalIncomplete = !globalGeneralSafe && significant.some((edge) => edge.sign === undefined)
  const generalTransitions = globalGeneralSafe ? [] : mergedGeneralEdges(significant).map((edge) => general(edge, edge.sign !== undefined))
  const redIncomplete = !stable(signals) && allEdges.some((edge) => !edge.discrete && (!edge.from.nativeSrgb || !edge.to.nativeSrgb || !noRedBetween(edge.from, edge.to)))
  const redTransitions = allEdges.filter((edge) => edge.discrete && !noRedBetween(edge.from, edge.to)).map(red)
  return {
    general: generalTransitions,
    red: redTransitions,
    generalIncomplete: generalIncomplete || !boundedPaint,
    redIncomplete: redIncomplete || !boundedPaint,
  }
}
