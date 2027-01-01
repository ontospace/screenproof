import { addRat, compareRat, decimalRational, formatRat, mulRat, subRat, ZERO, type Rational } from "../layout/rational"

export type MotionDirection = "normal" | "reverse" | "alternate" | "alternate-reverse"
export type MotionTiming = "smooth" | "step-start" | "step-end" | "sample"

export interface MotionPoint<T> {
  readonly offset: Rational
  readonly signal: T
  readonly timing?: MotionTiming
}

export interface MotionEdge<T> {
  readonly start: Rational
  readonly end: Rational
  readonly from: T
  readonly to: T
  readonly complete: boolean
  readonly discrete: boolean
}

export interface MotionTimingInput {
  readonly duration: Rational
  readonly iterations: Rational | "infinite"
  readonly delay: Rational
  readonly direction: MotionDirection
  readonly timing: MotionTiming
  readonly cap: number
}

const SECOND = decimalRational(1000)
const min = (a: Rational, b: Rational): Rational => (compareRat(a, b) <= 0 ? a : b)
const max = (a: Rational, b: Rational): Rational => (compareRat(a, b) >= 0 ? a : b)
const divideFloor = (a: Rational, b: Rational): bigint => (a[0] * b[1]) / (a[1] * b[0])
const ONE: Rational = [1n, 1n]

export const secondsApart = (end: Rational, start: Rational): ReturnType<typeof compareRat> => compareRat(subRat(end, start), SECOND)

const reverseProgress = (offset: Rational): Rational => subRat(ONE, offset)

const reverses = (direction: MotionDirection, iteration: bigint): boolean =>
  direction === "reverse" || (direction === "alternate" && iteration % 2n === 1n) || (direction === "alternate-reverse" && iteration % 2n === 0n)

const agrees = (a: Rational, b: Rational): boolean => compareRat(a, b) === 0

export const motionTimeline = <T>(points: readonly MotionPoint<T>[], spec: MotionTimingInput): { readonly edges: readonly MotionEdge<T>[]; readonly complete: boolean } => {
  if (spec.duration[0] === 0n || (spec.iterations !== "infinite" && spec.iterations[0] === 0n) || points.length < 2) return { edges: [], complete: true }
  const startingProgress = max(ZERO, subRat(ZERO, spec.delay))
  const activeEnd = spec.iterations === "infinite" ? undefined : mulRat(spec.duration, spec.iterations)
  if (activeEnd !== undefined && compareRat(activeEnd, startingProgress) <= 0) return { edges: [], complete: true }

  // Once two periods and one window have passed, every periodic alignment has
  // been covered. A finite terminal boundary is counted separately by its caller.
  const horizon = addRat(startingProgress, addRat(SECOND, mulRat(spec.duration, [4n, 1n])))
  const end = activeEnd === undefined ? horizon : min(activeEnd, horizon)
  const edges: MotionEdge<T>[] = []
  let prior: { readonly progress: Rational; readonly signal: T } | undefined
  let iteration = divideFloor(startingProgress, spec.duration)
  let iterations = 0
  while (iterations <= spec.cap) {
    iterations += 1
    const base = mulRat(spec.duration, [iteration, 1n])
    if (compareRat(base, end) >= 0) return { edges, complete: true }
    const reverse = reverses(spec.direction, iteration)
    const sequence = reverse ? [...points].reverse() : points
    const coordinate = (point: MotionPoint<T>): Rational => addRat(base, mulRat(spec.duration, reverse ? reverseProgress(point.offset) : point.offset))
    const first = sequence[0]!
    const begin = coordinate(first)
    if (prior !== undefined && agrees(prior.progress, begin) && compareRat(begin, startingProgress) >= 0) {
      edges.push({ start: addRat(begin, spec.delay), end: addRat(begin, spec.delay), from: prior.signal, to: first.signal, complete: true, discrete: true })
    }
    for (let index = 1; index < sequence.length; index += 1) {
      const left = sequence[index - 1]!
      const right = sequence[index]!
      const timeLeft = coordinate(left)
      const timeRight = coordinate(right)
      const timing = (reverse ? right.timing : left.timing) ?? spec.timing
      const instant = timing === "step-start" ? (reverse ? timeRight : timeLeft) : timing === "step-end" ? (reverse ? timeLeft : timeRight) : undefined
      const intervalStart = instant ?? timeLeft
      const intervalEnd = instant ?? timeRight
      if (compareRat(intervalEnd, startingProgress) < 0 || compareRat(intervalStart, end) > 0) continue
      if (instant !== undefined && compareRat(instant, end) === 0 && compareRat(timeRight, end) > 0) continue
      const complete = compareRat(intervalStart, startingProgress) >= 0 && compareRat(intervalEnd, end) <= 0
      // Direct sample specs describe continuous changes between the supplied sample
      // instants. A fractional boundary supplies no new full opposing transition.
      edges.push({
        start: addRat(max(intervalStart, startingProgress), spec.delay),
        end: addRat(min(intervalEnd, end), spec.delay),
        from: left.signal,
        to: right.signal,
        complete,
        discrete: instant !== undefined || timing === "sample",
      })
      if (edges.length >= spec.cap) return { edges, complete: false }
    }
    const last = sequence.at(-1)!
    prior = { progress: coordinate(last), signal: last.signal }
    iteration += 1n
  }
  return { edges, complete: false }
}

export interface FlashTransition {
  readonly start: Rational
  readonly end: Rational
  readonly direction?: -1 | 1
  readonly possible: boolean
  readonly complete: boolean
  readonly from?: string
  readonly to?: string
}

const overlapWindowUpper = (signals: readonly FlashTransition[], boundaryTransitions: number): number => {
  const positions: { at: Rational; begin: boolean }[] = []
  for (const signal of signals) {
    if (!signal.possible) continue
    positions.push({ at: subRat(signal.start, SECOND), begin: true }, { at: signal.end, begin: false })
  }
  positions.sort((a, b) => compareRat(a.at, b.at) || Number(b.begin) - Number(a.begin))
  let live = 0
  let best = 0
  for (const position of positions) {
    live += position.begin ? 1 : -1
    best = Math.max(best, live)
  }
  return Math.floor((best + boundaryTransitions) / 2)
}

const opposing = (a: FlashTransition, b: FlashTransition, red: boolean): boolean =>
  red ? a.from !== undefined && a.to !== undefined && a.from === b.to && a.to === b.from : a.direction !== undefined && b.direction !== undefined && a.direction !== b.direction

export interface FlashWindow {
  readonly lower: number
  readonly upper: number
  readonly witness?: readonly { readonly startMs: string; readonly endMs: string }[]
}

/** A lower witness has four disjoint full pairs. The upper bound allows every possible endpoint transition. */
export const inspectFlashWindows = (signals: readonly FlashTransition[], red: boolean, boundaries: number): FlashWindow => {
  let best: readonly FlashTransition[] = []
  for (let index = 0; index < signals.length; index += 1) {
    const first = signals[index]!
    if (!first.complete) continue
    const window: FlashTransition[] = []
    let candidate: FlashTransition | undefined
    for (let cursor = index; cursor < signals.length && cursor <= index + 64; cursor += 1) {
      const signal = signals[cursor]!
      if (secondsApart(signal.end, first.start) > 0) break
      if (!signal.complete) {
        candidate = undefined
        continue
      }
      if (candidate !== undefined && opposing(candidate, signal, red)) {
        window.push(candidate, signal)
        candidate = undefined
        if (window.length === 8) break
      } else {
        candidate = signal
      }
    }
    if (window.length > best.length) best = window
    if (best.length === 8) break
  }
  const lower = best.length / 2
  const upper = Math.max(lower, overlapWindowUpper(signals, boundaries))
  return {
    lower,
    upper,
    ...(best.length === 0 ? {} : { witness: best.map(({ start, end }) => ({ startMs: formatRat(start), endMs: formatRat(end) })) }),
  }
}
