// lemmascript-exempt(io-adapter): P18a 1-second sliding-window <= 3Hz flash analyzer, specificity-resolved reduced-motion, and animationend liveness.
import type { RuleDiagnostic } from "../../kernel/types"
import { linearizeInterval, parseColor, relativeLuminanceInterval } from "../color/contrast"
import type { ColorInput } from "../color/contrast"

/** One stop in a CSS `@keyframes` animation. */
export interface KeyframeStop {
  /** Offset in `[0, 1]` (or `[0, 100]` when percentage; values > 1 are divided by 100). */
  readonly offset: number
  readonly backgroundColor?: ColorInput
  readonly color?: ColorInput
  /** Explicit luminance override in `[0, 1]` when testing synthetic flashes. */
  readonly luminance?: number
}

/** One CSS style rule for specificity-resolved `prefers-reduced-motion` analysis. */
export interface MotionStyleRule {
  readonly selector: string
  readonly inReducedMotionMedia: boolean
  readonly important?: boolean
  readonly animation?: string
  readonly animationDurationMs?: number
  readonly animationIterationCount?: number | "infinite"
}

/** Animation spec checked for P18a photosensitivity flashes, reduced-motion neutralization, and `animationend` liveness. */
export interface MotionAnimationSpec {
  readonly name: string
  readonly durationMs: number
  readonly iterationCount: number | "infinite"
  readonly keyframes: readonly KeyframeStop[]
  readonly styleRules?: readonly MotionStyleRule[]
  readonly awaitsAnimationEnd?: boolean
  readonly hasReducedMotionFallback?: boolean
}

interface SamplePoint {
  readonly timeMs: number
  readonly luminance: number
  readonly r: number
  readonly g: number
  readonly b: number
}

const normalizeOffset = (raw: number, isPercentScale: boolean): number => (isPercentScale ? Math.max(0, Math.min(1, raw / 100)) : Math.max(0, Math.min(1, raw)))

const extractChannels = (stop: KeyframeStop): { readonly luminance: number; readonly r: number; readonly g: number; readonly b: number } | undefined => {
  if (stop.luminance !== undefined) {
    return { luminance: stop.luminance, r: stop.luminance, g: stop.luminance, b: stop.luminance }
  }
  const color = stop.backgroundColor ?? stop.color
  if (color === undefined) return undefined
  const parsed = parseColor(color)
  if (!parsed.ok) return undefined
  const lum = relativeLuminanceInterval(parsed.value)
  const lr = linearizeInterval(parsed.value.r)
  const lg = linearizeInterval(parsed.value.g)
  const lb = linearizeInterval(parsed.value.b)
  return {
    luminance: (lum.lo + lum.hi) / 2,
    r: (lr.lo + lr.hi) / 2,
    g: (lg.lo + lg.hi) / 2,
    b: (lb.lo + lb.hi) / 2,
  }
}

/** Return true when an RGB sample counts as WCAG 2.1 saturated red (`R/(R+G+B) >= 0.8`). */
const isSaturatedRed = (r: number, g: number, b: number): boolean => {
  const sum = r + g + b
  return sum > 0 && r / sum >= 0.8
}

/** Compute CSS specificity tuple `[ids, classesAndAttrsAndPseudos, types]` for a single selector. */
export const computeCssSpecificity = (selector: string): readonly [number, number, number] => {
  const cleaned = selector.replaceAll(/:not\(([^)]*)\)/g, " $1 ")
  const ids = (cleaned.match(/#[A-Za-z_-][A-Za-z0-9_-]*/g) ?? []).length
  const classes = (cleaned.match(/\.[A-Za-z_-][A-Za-z0-9_-]*/g) ?? []).length
  const attrs = (cleaned.match(/\[[^\]]+\]/g) ?? []).length
  const pseudoClasses = (cleaned.match(/(?<!:):[A-Za-z-]+/g) ?? []).length
  const noSpecial = cleaned
    .replaceAll(/#[A-Za-z_-][A-Za-z0-9_-]*/g, " ")
    .replaceAll(/\.[A-Za-z_-][A-Za-z0-9_-]*/g, " ")
    .replaceAll(/\[[^\]]+\]/g, " ")
    .replaceAll(/::?[A-Za-z-]+(?:\([^)]*\))?/g, " ")
    .replaceAll(/[>+~*,()]/g, " ")
  const types = noSpecial
    .trim()
    .split(/\s+/)
    .filter((tok) => tok.length > 0 && /^[A-Za-z][A-Za-z0-9-]*$/.test(tok)).length
  return [ids, classes + attrs + pseudoClasses, types]
}

const compareRulePriority = (a: MotionStyleRule, b: MotionStyleRule): number => {
  const impA = a.important === true ? 1 : 0
  const impB = b.important === true ? 1 : 0
  if (impA !== impB) return impA - impB
  const sa = computeCssSpecificity(a.selector)
  const sb = computeCssSpecificity(b.selector)
  if (sa[0] !== sb[0]) return sa[0] - sb[0]
  if (sa[1] !== sb[1]) return sa[1] - sb[1]
  return sa[2] - sb[2]
}

/** Check whether `@media (prefers-reduced-motion: reduce)` wins by CSS specificity + `!important` to neutralize motion. */
export const checkReducedMotionNeutralized = (
  rules: readonly MotionStyleRule[]
): { readonly neutralized: boolean; readonly winningRule?: MotionStyleRule; readonly reason: string } => {
  if (rules.length === 0) return { neutralized: false, reason: "no prefers-reduced-motion rule present" }
  const activeRules = rules.filter((r) => !r.inReducedMotionMedia)
  const reducedRules = rules.filter((r) => r.inReducedMotionMedia)
  if (reducedRules.length === 0) return { neutralized: false, reason: "no @media (prefers-reduced-motion: reduce) override" }

  const bestActive = activeRules.reduce<MotionStyleRule | undefined>((best, cur) => (best === undefined || compareRulePriority(cur, best) >= 0 ? cur : best), undefined)
  const bestReduced = reducedRules.reduce<MotionStyleRule | undefined>((best, cur) => (best === undefined || compareRulePriority(cur, best) >= 0 ? cur : best), undefined)
  if (bestReduced === undefined) return { neutralized: false, reason: "missing reduced-motion rule" }

  if (bestActive !== undefined && compareRulePriority(bestReduced, bestActive) < 0) {
    return {
      neutralized: false,
      winningRule: bestActive,
      reason: `reduced-motion rule '${bestReduced.selector}' loses specificity/!important to '${bestActive.selector}'`,
    }
  }
  const disables =
    bestReduced.animation === "none" || (bestReduced.animationDurationMs !== undefined && bestReduced.animationDurationMs <= 1) || bestReduced.animationIterationCount === 1
  return disables
    ? { neutralized: true, winningRule: bestReduced, reason: `neutralized by '${bestReduced.selector}'` }
    : { neutralized: false, winningRule: bestReduced, reason: `winning reduced-motion rule '${bestReduced.selector}' does not disable or shorten animation` }
}

interface FlashEvent {
  readonly timeMs: number
  readonly kind: "general" | "red"
}

const detectOpposingFlashEvents = (samples: readonly SamplePoint[]): readonly FlashEvent[] => {
  if (samples.length < 2) return []
  const events: FlashEvent[] = []
  let lastGenDir: 1 | -1 | 0 = 0
  let lastGenVal = samples[0]!.luminance
  let lastRedDir: 1 | -1 | 0 = 0
  let lastRedVal = isSaturatedRed(samples[0]!.r, samples[0]!.g, samples[0]!.b) ? samples[0]!.r - samples[0]!.g - samples[0]!.b : 0

  for (let i = 1; i < samples.length; i += 1) {
    const cur = samples[i]!
    const delta = cur.luminance - lastGenVal
    const darker = Math.min(cur.luminance, lastGenVal)
    if (Math.abs(delta) >= 0.1 && darker < 0.8) {
      const dir: 1 | -1 = delta > 0 ? 1 : -1
      if (lastGenDir !== 0 && dir !== lastGenDir) {
        events.push({ timeMs: cur.timeMs, kind: "general" })
      }
      lastGenDir = dir
      lastGenVal = cur.luminance
    } else if (lastGenDir === 0) {
      lastGenVal = cur.luminance
    }

    const redVal = isSaturatedRed(cur.r, cur.g, cur.b) ? cur.r - cur.g - cur.b : 0
    const redDelta = redVal - lastRedVal
    if (Math.abs(redDelta) * 320 >= 20) {
      const rdir: 1 | -1 = redDelta > 0 ? 1 : -1
      if (lastRedDir !== 0 && rdir !== lastRedDir) {
        events.push({ timeMs: cur.timeMs, kind: "red" })
      }
      lastRedDir = rdir
      lastRedVal = redVal
    } else if (lastRedDir === 0) {
      lastRedVal = redVal
    }
  }
  return events
}

/**
 * P18a: 1-second sliding-window `<= 3Hz` flash analyzer across `@keyframes` stops,
 * specificity-resolved `prefers-reduced-motion` check, and `animationend` liveness verification.
 */
export const analyzeMotionFlash = (
  spec: MotionAnimationSpec
): { readonly ok: boolean; readonly maxGeneralFlashesPerSec: number; readonly maxRedFlashesPerSec: number; readonly diagnostics: readonly RuleDiagnostic[] } => {
  const diagnostics: RuleDiagnostic[] = []
  const isPercentScale = spec.keyframes.some((s) => s.offset > 1)
  const sortedStops = [...spec.keyframes]
    .map((s) => ({ offset: normalizeOffset(s.offset, isPercentScale), ch: extractChannels(s) }))
    .filter((x): x is { offset: number; ch: { luminance: number; r: number; g: number; b: number } } => x.ch !== undefined)
    .sort((a, b) => a.offset - b.offset)

  let maxGeneral = 0
  let maxRed = 0

  if (sortedStops.length >= 2 && spec.durationMs > 0) {
    const iterations = spec.iterationCount === "infinite" ? Math.max(2, Math.ceil(1000 / spec.durationMs) + 1) : Math.max(1, spec.iterationCount)
    const samples: SamplePoint[] = []
    for (let it = 0; it < iterations; it += 1) {
      const base = it * spec.durationMs
      for (const s of sortedStops) {
        // Only deduplicate identical boundary sample between end of cycle k and start of cycle k+1.
        if (it > 0 && s.offset === 0 && samples.length > 0) {
          const prev = samples[samples.length - 1]!
          if (
            Math.abs(prev.timeMs - base) < 1e-6 &&
            Math.abs(prev.luminance - s.ch.luminance) < 1e-6 &&
            Math.abs(prev.r - s.ch.r) < 1e-6 &&
            Math.abs(prev.g - s.ch.g) < 1e-6 &&
            Math.abs(prev.b - s.ch.b) < 1e-6
          ) {
            continue
          }
        }
        samples.push({ timeMs: base + s.offset * spec.durationMs, ...s.ch })
      }
    }
    const events = detectOpposingFlashEvents(samples)
    const genTimes = events.filter((e) => e.kind === "general").map((e) => e.timeMs)
    const redTimes = events.filter((e) => e.kind === "red").map((e) => e.timeMs)

    const maxIn1s = (times: readonly number[]): number => {
      let best = 0
      let left = 0
      for (let right = 0; right < times.length; right += 1) {
        while (left <= right && times[right]! - times[left]! >= 1000) left += 1
        const flashes = Math.ceil((right - left + 1) / 2)
        if (flashes > best) best = flashes
      }
      return best
    }

    maxGeneral = maxIn1s(genTimes)
    maxRed = maxIn1s(redTimes)

    if (maxGeneral > 3) {
      diagnostics.push({
        ruleId: "screenproof/motion-flash-hz",
        severity: "error",
        location: spec.name,
        message: `Animation '${spec.name}' produces ${maxGeneral} opposing >=10% luminance flashes within a 1s sliding window (WCAG 2.3.1 limit is <= 3Hz).`,
        proofLevel: "interval-proved",
        counterexample: `flashesPerSec=${maxGeneral}`,
      })
    }
    if (maxRed > 3) {
      diagnostics.push({
        ruleId: "screenproof/motion-red-flash-hz",
        severity: "error",
        location: spec.name,
        message: `Animation '${spec.name}' produces ${maxRed} saturated-red flashes within a 1s sliding window (WCAG 2.3.1 limit is <= 3Hz).`,
        proofLevel: "interval-proved",
        counterexample: `redFlashesPerSec=${maxRed}`,
      })
    }
  }

  let reducedMotionNeutralized = false
  if (spec.styleRules !== undefined && spec.styleRules.length > 0) {
    const rm = checkReducedMotionNeutralized(spec.styleRules)
    reducedMotionNeutralized = rm.neutralized
    if (!rm.neutralized) {
      diagnostics.push({
        ruleId: "screenproof/motion-reduced-motion",
        severity: "error",
        location: spec.name,
        message: `Animation '${spec.name}' is not neutralized under prefers-reduced-motion: ${rm.reason}.`,
        proofLevel: "static-ir-proved",
      })
    }
  }

  if (spec.awaitsAnimationEnd === true) {
    if (spec.iterationCount === "infinite") {
      diagnostics.push({
        ruleId: "screenproof/motion-animationend-liveness",
        severity: "error",
        location: spec.name,
        message: `Workflow awaits 'animationend' on infinite animation '${spec.name}' which will never terminate.`,
        proofLevel: "static-ir-proved",
      })
    }
    if ((reducedMotionNeutralized || spec.durationMs <= 0) && spec.hasReducedMotionFallback !== true) {
      diagnostics.push({
        ruleId: "screenproof/motion-animationend-liveness",
        severity: "error",
        location: spec.name,
        message: `Workflow awaits 'animationend' on '${spec.name}' without fallback when duration is 0 or neutralized by prefers-reduced-motion.`,
        proofLevel: "static-ir-proved",
      })
    }
  }

  return { ok: diagnostics.length === 0, maxGeneralFlashesPerSec: maxGeneral, maxRedFlashesPerSec: maxRed, diagnostics }
}
