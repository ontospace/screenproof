import { componentValues } from "../../lang/css/tokens"
import type { RuleDiagnostic } from "../../kernel/types"
import type { ColorInput } from "../color/contrast"
import { compareRat, decimalRational, formatRat, mulRat, parseRat, ZERO, type Rational } from "../layout/rational"
import { checkReducedMotionNeutralized, type MotionStyleRule } from "./reduced"
import { flashSignal, measureSignals } from "./signal"
import { inspectFlashWindows, motionTimeline, type FlashWindow, type MotionDirection, type MotionTiming } from "./timeline"

export { checkReducedMotionNeutralized, computeCssSpecificity } from "./reduced"
export type { MotionStyleRule } from "./reduced"

export interface KeyframeStop {
  /** A fraction, or a percentage if another offset exceeds 1 in the portable spec. */
  readonly offset: number
  /** Exact normalized fraction emitted by CSS lowering. */
  readonly offsetExact?: string
  readonly backgroundColor?: ColorInput
  readonly color?: ColorInput
  /** Explicit luminance when checking a declared scalar trace. */
  readonly luminance?: number
  readonly timing?: MotionTiming
}

/** Animation property track and its CSS timing, or a portable declared sample trace. */
export interface MotionAnimationSpec {
  readonly name: string
  readonly durationMs: number
  readonly iterationCount: number | "infinite"
  readonly keyframes: readonly KeyframeStop[]
  readonly delayMs?: number
  readonly direction?: MotionDirection
  readonly timing?: MotionTiming
  /** Maximum unmodeled single paint transitions when an animation is applied or removed. */
  readonly boundaryTransitions?: 0 | 1 | 2
  readonly styleRules?: readonly MotionStyleRule[]
  readonly awaitsAnimationEnd?: boolean
  readonly hasReducedMotionFallback?: boolean
}

export interface MotionAnalysisResult {
  readonly ok: boolean
  readonly status: "proved" | "refuted" | "inconclusive" | "not-applicable"
  readonly maxGeneralFlashesPerSec: number
  readonly maxRedFlashesPerSec: number
  readonly general: FlashWindow
  readonly red: FlashWindow
  readonly transitionCount: number
  /** Independently evaluated frequency, preference and wait properties. */
  readonly checkedCount: number
  readonly diagnostics: readonly RuleDiagnostic[]
}

const zeroWindow = { lower: 0, upper: 0 }
const cap = 2048
const validNumber = (n: number): boolean => Number.isFinite(n) && Math.abs(n) <= 1e12
const nameOf = "screenproof/motion-flash"
const timings = new Set<MotionTiming>(["sample", "smooth", "step-start", "step-end"])
const directions = new Set<MotionDirection>(["normal", "reverse", "alternate", "alternate-reverse"])

const validStop = (stop: KeyframeStop): boolean =>
  stop !== null && typeof stop === "object" && (stop.timing === undefined || timings.has(stop.timing)) && (stop.offsetExact === undefined || typeof stop.offsetExact === "string")

export const analyzeMotionFlash = (spec: MotionAnimationSpec): MotionAnalysisResult => {
  if (spec === null || typeof spec !== "object" || typeof spec.name !== "string")
    return {
      ok: false,
      status: "inconclusive",
      maxGeneralFlashesPerSec: 0,
      maxRedFlashesPerSec: 0,
      general: zeroWindow,
      red: zeroWindow,
      transitionCount: 0,
      checkedCount: 0,
      diagnostics: [{ ruleId: nameOf, location: "motion model", severity: "inconclusive", proofLevel: "unverified", message: "Animation model needs a name and a timed trace." }],
    }
  const diagnostics: RuleDiagnostic[] = []
  const incomplete = (message: string): void => {
    diagnostics.push({ ruleId: nameOf, location: spec.name, severity: "inconclusive", proofLevel: "unverified", message })
  }
  let general = zeroWindow as FlashWindow
  let red = zeroWindow as FlashWindow
  let transitionCount = 0
  let checked = false
  let timelineClosed = true
  let generalIncomplete = false
  let redIncomplete = false
  const timing = spec.timing ?? "sample"
  const duration = spec.durationMs
  const delay = spec.delayMs ?? 0
  const iterations = spec.iterationCount
  const frames = Array.isArray(spec.keyframes) ? spec.keyframes : []
  const scale = frames.some((stop) => validStop(stop) && stop.offset > 1) ? 100 : 1
  const boundaries = spec.boundaryTransitions ?? 0
  if (
    !Array.isArray(spec.keyframes) ||
    !frames.every(validStop) ||
    !timings.has(timing) ||
    (spec.direction !== undefined && !directions.has(spec.direction)) ||
    ![0, 1, 2].includes(boundaries)
  ) {
    incomplete("Animation trace fields, frame timing, direction, or paint boundary count are invalid.")
  } else if (!validNumber(duration) || duration < 0 || !validNumber(delay) || (iterations !== "infinite" && (!validNumber(iterations) || iterations < 0))) {
    incomplete("Animation duration, delay, and iteration count must be finite bounded CSS time values.")
  } else if (duration > 0 && iterations !== 0) {
    const points = frames
      .flatMap((stop) => {
        const rational =
          stop.offsetExact === undefined
            ? validNumber(stop.offset) && stop.offset >= 0 && stop.offset <= scale
              ? mulRat(decimalRational(stop.offset), [1n, BigInt(scale)])
              : undefined
            : stop.offsetExact.length <= 96
              ? parseRat(stop.offsetExact)
              : undefined
        const signal = flashSignal(stop.backgroundColor ?? stop.color, stop.luminance)
        return rational !== undefined && rational[0] >= 0 && rational[0] <= rational[1] && signal !== undefined
          ? [{ offset: rational, signal, ...(stop.timing === undefined ? {} : { timing: stop.timing }) }]
          : []
      })
      .sort((a, b) => compareRat(a.offset, b.offset))
    const first = points[0]?.offset
    const last = points.at(-1)?.offset
    if (points.length !== frames.length || first === undefined || last === undefined) {
      incomplete("Some keyframes have unknown visible paint, unsupported colors, or invalid offsets.")
    } else if (first[0] !== 0n || last[0] !== last[1]) {
      incomplete("The animation track needs the computed underlying value at a missing endpoint.")
    } else if (points.some((point, index) => index > 0 && compareRat(point.offset, points[index - 1]!.offset) === 0)) {
      incomplete("The animation has multiple unresolved values at the same keyframe offset.")
    } else {
      checked = true
      const stationary = points.every((point) => point.signal.identity !== undefined && point.signal.identity === points[0]!.signal.identity)
      const timeline = stationary
        ? { edges: [], complete: true }
        : motionTimeline(points, {
            duration: decimalRational(duration),
            delay: decimalRational(delay),
            iterations: iterations === "infinite" ? "infinite" : decimalRational(iterations),
            direction: spec.direction ?? "normal",
            timing,
            cap,
          })
      const signal = measureSignals(
        timeline.edges,
        points.map((point) => point.signal),
        timing !== "smooth" && points.every((point) => point.timing !== "smooth"),
        true
      )
      general = inspectFlashWindows(signal.general, false, boundaries)
      red = inspectFlashWindows(signal.red, true, boundaries)
      timelineClosed = timeline.complete
      transitionCount = timeline.edges.length
      generalIncomplete = signal.generalIncomplete
      redIncomplete = signal.redIncomplete
    }
  } else {
    checked = true
  }

  const report = (count: FlashWindow, redFlash: boolean, unmodeled: boolean): void => {
    const ruleId = redFlash ? "screenproof/motion-red-flash-hz" : "screenproof/motion-flash-hz"
    const kind = redFlash ? "red" : "general luminance"
    if (count.lower >= 4) {
      diagnostics.push({
        ruleId,
        location: spec.name,
        severity: "error",
        proofLevel: "interval-proved",
        message: `Animation '${spec.name}' contains at least four ${kind} flashes in one second. This compares the animation to the three-flash frequency limit.`,
        counterexample: JSON.stringify({
          kind,
          flashes: count.lower,
          transitions: count.witness,
          durationMs: duration,
          iterationCount: iterations,
          delayMs: delay,
          direction: spec.direction ?? "normal",
        }),
      })
    } else if (unmodeled || count.upper > 3 || !timelineClosed) {
      incomplete(
        `Cannot establish the three-${kind}-flash limit: ${!timelineClosed ? `transition bound of ${cap} exceeded` : unmodeled ? "interpolated paint can have an unmodeled extremum or chromaticity change" : `window bound is [${count.lower}, ${count.upper}]`}.`
      )
    }
  }
  if (checked) {
    report(general, false, generalIncomplete)
    report(red, true, redIncomplete)
  }

  let reduced: ReturnType<typeof checkReducedMotionNeutralized> | undefined
  if (spec.styleRules !== undefined && !Array.isArray(spec.styleRules)) incomplete("Reduced-motion rules must be an array of animation style inputs.")
  if (Array.isArray(spec.styleRules) && spec.styleRules.length > 0) {
    reduced = checkReducedMotionNeutralized(spec.styleRules)
    if (!reduced.neutralized)
      diagnostics.push({
        ruleId: "screenproof/motion-reduced-motion",
        location: spec.name,
        severity: reduced.inconclusive ? "inconclusive" : "error",
        proofLevel: reduced.inconclusive ? "unverified" : "static-ir-proved",
        message: `Animation '${spec.name}' has no established reduced-motion neutralization: ${reduced.reason}.`,
      })
  }
  if (spec.awaitsAnimationEnd === true) {
    if (iterations === "infinite" && validNumber(duration) && duration > 0)
      diagnostics.push({
        ruleId: "screenproof/motion-animationend-liveness",
        severity: "error",
        location: spec.name,
        message: `Workflow awaits animationend on infinite animation '${spec.name}'.`,
        proofLevel: "static-ir-proved",
        counterexample: `duration=${formatRat(decimalRational(duration))}ms; iterations=infinite`,
      })
    if (reduced?.neutralized && spec.hasReducedMotionFallback !== true)
      incomplete("An animationend waiter needs fallback evidence when the reduced-motion cascade can remove its animation.")
  }

  const status = diagnostics.some(({ severity }) => severity === "error") ? "refuted" : diagnostics.length > 0 ? "inconclusive" : checked ? "proved" : "not-applicable"
  const max = ({ lower, upper }: FlashWindow): number => (lower > 3 ? lower : upper)
  return {
    ok: status === "proved" || status === "not-applicable",
    status,
    maxGeneralFlashesPerSec: max(general),
    maxRedFlashesPerSec: max(red),
    general,
    red,
    transitionCount,
    checkedCount: (checked ? 2 : 0) + Number(reduced !== undefined) + Number(spec.awaitsAnimationEnd === true),
    diagnostics,
  }
}

/** Read a keyframe offset as an exact normalized ratio without rounding it through a float. */
export const parseAnimationOffset = (text: string): Rational | undefined => {
  const lower = text.toLowerCase()
  if (lower === "from") return ZERO
  if (lower === "to") return [1n, 1n]
  const tokens = lower.length > 80 ? undefined : componentValues(lower)
  const [number, unit] = tokens ?? []
  if (tokens?.length !== 2 || number?.kind !== "number" || unit?.value !== "%" || unit.gap === true) return undefined
  const [mantissa = "", exponent = "0"] = number.value.split("e")
  const [integral = "", fractional = ""] = mantissa.replace("+", "").split(".")
  const shift = Number(exponent) - fractional.length - 2
  if (!Number.isSafeInteger(shift) || Math.abs(shift) > 80) return undefined
  const coefficient = BigInt(integral === "-" ? `-${fractional}` : integral + fractional)
  const result: Rational = shift < 0 ? [coefficient, 10n ** BigInt(-shift)] : [coefficient * 10n ** BigInt(shift), 1n]
  return result[0] >= 0n && result[0] <= result[1] ? parseRat(`${result[0]}/${result[1]}`) : undefined
}
