// P14 WCAG 2.1/2.2 contrast (default), opt-in APCA, and Machado CVD checks using outward-rounded interval arithmetic.
import type { RuleDiagnostic } from "../../kernel/types"
import { computeDigest, mintEngineReceipt } from "../../receipt"
import type { EngineReceipt } from "../../receipt"
import { interval, intervalAdd, intervalClamp, intervalDiv, intervalHull, isFiniteInterval, intervalMul, intervalScale, intervalSub, pointInterval } from "../layout/interval"
import type { Interval } from "../layout/interval"

import { parseColor, type ColorInput, type RgbaInterval } from "./parse"
import { decimal, rationalPower } from "./power"

export { parseColor } from "./parse"
export type { ColorInput, RgbaColor, RgbaInterval } from "./parse"

/** Enclose both sRGB transfer branches when the channel interval crosses the cutoff. */
export const linearizeInterval = (ch: Interval): Interval => {
  const { lo, hi } = intervalClamp(ch, 0, 1)
  if (lo === hi && (lo === 0 || lo === 1)) return pointInterval(lo)
  const cutoff = decimal(0.04045)
  const linear = lo <= cutoff.hi ? intervalDiv(interval(lo, Math.min(hi, cutoff.hi)), decimal(12.92)) : undefined
  const shifted = hi >= cutoff.lo ? intervalDiv(intervalAdd(interval(Math.max(lo, cutoff.lo), hi), decimal(0.055)), decimal(1.055)) : undefined
  const nonlinear = shifted === undefined ? undefined : rationalPower(shifted, 12, 5)
  const enclosure = linear === undefined ? nonlinear! : nonlinear === undefined ? linear : intervalHull(linear, nonlinear)
  return intervalClamp(enclosure, 0, 1)
}

/** Conservative outward-rounded alpha compositing `fg OVER bg`. */
export const compositeOverInterval = (fg: RgbaInterval, bg: RgbaInterval): RgbaInterval => {
  const invFgA = intervalSub(pointInterval(1), fg.a)
  const outA = intervalClamp(intervalAdd(fg.a, intervalMul(bg.a, invFgA)), 0, 1)
  const blend = (fc: Interval, bc: Interval): Interval => {
    const premul = intervalAdd(intervalMul(fc, fg.a), intervalMul(bc, intervalMul(bg.a, invFgA)))
    return outA.lo <= 1e-9 ? interval(0, 1) : intervalClamp(intervalDiv(premul, outA), 0, 1)
  }
  return { r: blend(fg.r, bg.r), g: blend(fg.g, bg.g), b: blend(fg.b, bg.b), a: outA }
}

/** Outward-rounded WCAG 2.1/2.2 relative luminance interval `L in [0, 1]`. */
export const relativeLuminanceInterval = (c: RgbaInterval): Interval => {
  const channels = [c.r, c.g, c.b]
  if (channels.every((ch) => ch.hi === 0)) return pointInterval(0)
  if (channels.every((ch) => ch.lo === 1)) return pointInterval(1)
  const r = intervalMul(linearizeInterval(c.r), decimal(0.2126))
  const g = intervalMul(linearizeInterval(c.g), decimal(0.7152))
  const b = intervalMul(linearizeInterval(c.b), decimal(0.0722))
  return intervalClamp(intervalAdd(intervalAdd(r, g), b), 0, 1)
}

/** Outward-rounded WCAG 2.1/2.2 contrast ratio interval `[minRatio, maxRatio]`. */
export const wcagContrastInterval = (l1: Interval, l2: Interval): Interval => {
  const lighter = interval(Math.max(l1.lo, l2.lo), Math.max(l1.hi, l2.hi))
  const darker = interval(Math.min(l1.lo, l2.lo), Math.min(l1.hi, l2.hi))
  if (lighter.lo === 1 && darker.hi === 0) return pointInterval(21)
  const offset = decimal(0.05)
  const raw = intervalDiv(intervalAdd(lighter, offset), intervalAdd(darker, offset))
  return intervalClamp(raw, 1, 21)
}

const apcaLuminance = (c: RgbaInterval): Interval => {
  const r = intervalMul(rationalPower(c.r, 12, 5), decimal(0.2126729))
  const g = intervalMul(rationalPower(c.g, 12, 5), decimal(0.7151522))
  const b = intervalMul(rationalPower(c.b, 12, 5), decimal(0.072175))
  const sum = intervalAdd(intervalAdd(r, g), b)
  const y = interval(Math.max(0, sum.lo), Math.max(0, sum.hi))
  const black = decimal(0.022)
  if (y.lo >= black.hi) return y
  const dim = interval(y.lo, Math.min(y.hi, black.hi))
  const soft = intervalAdd(dim, rationalPower(intervalSub(black, dim), 707, 500))
  return y.hi < black.lo ? soft : intervalHull(soft, interval(Math.max(y.lo, black.lo), y.hi))
}

/** Opt-in APCA signed contrast (0.0.98G-4g constants). Each possible polarity and
 * clipping branch contributes to the enclosure, including interior zero contrast.
 */
export const apcaContrastInterval = (fg: RgbaInterval, bg: RgbaInterval): Interval => {
  const yt = apcaLuminance(fg)
  const yb = apcaLuminance(bg)
  const delta = intervalSub(yb, yt)
  const cutoff = decimal(0.0005)
  const clip = decimal(0.1)
  const offset = decimal(0.027)
  const options: Interval[] = []
  if (delta.lo <= cutoff.hi && delta.hi >= -cutoff.hi) options.push(pointInterval(0))
  if (delta.hi >= cutoff.lo) {
    const raw = intervalMul(intervalSub(rationalPower(yb, 14, 25), rationalPower(yt, 57, 100)), decimal(1.14))
    if (raw.lo < clip.hi) options.push(pointInterval(0))
    if (raw.hi >= clip.lo) options.push(intervalScale(intervalSub(interval(Math.max(raw.lo, clip.lo), raw.hi), offset), 100))
  }
  if (delta.lo <= -cutoff.lo) {
    const raw = intervalMul(intervalSub(rationalPower(yb, 13, 20), rationalPower(yt, 31, 50)), decimal(1.14))
    if (raw.hi > -clip.hi) options.push(pointInterval(0))
    if (raw.lo <= -clip.lo) options.push(intervalScale(intervalAdd(interval(raw.lo, Math.min(raw.hi, -clip.lo)), offset), 100))
  }
  return options.reduce((hull, part) => intervalHull(hull, part), { lo: Infinity, hi: -Infinity })
}

/** Result of P14 contrast verification. */
export interface ContrastCheckResult {
  readonly status: "proved" | "failed" | "inconclusive"
  readonly ratio: Interval
  readonly apcaLc?: Interval
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
}

const validationFailure = (id: string, reason: string, malformed: boolean): ContrastCheckResult => ({
  status: malformed ? "failed" : "inconclusive",
  ratio: interval(1, 21),
  diagnostics: [
    {
      ruleId: "screenproof/color-contrast",
      severity: malformed ? "error" : "inconclusive",
      location: id,
      message: `Contrast check for '${id}' could not evaluate the model (${reason}).`,
      proofLevel: "unverified",
    },
  ],
})

const showColor = (color: RgbaInterval): readonly number[] => [color.r.lo, color.g.lo, color.b.lo, color.a.lo]

const colorSamples = (raw: ColorInput, color: RgbaInterval): readonly RgbaInterval[] => {
  if (typeof raw === "string") return [color]
  const sample = (side: keyof Interval): RgbaInterval => ({
    r: pointInterval(color.r[side]),
    g: pointInterval(color.g[side]),
    b: pointInterval(color.b[side]),
    a: pointInterval(color.a[side]),
  })
  return [sample("lo"), sample("hi")]
}

const effective = (fg: RgbaInterval, bg: RgbaInterval): RgbaInterval => (fg.a.lo < 1 ? compositeOverInterval(fg, bg) : fg)

const maxAbs = (range: Interval): number => Math.max(Math.abs(range.lo), Math.abs(range.hi))

/** Verify WCAG 2.1/2.2 contrast and optional APCA over conservative sRGB intervals. */
export const checkContrast = (input: {
  readonly id: string
  readonly foreground: ColorInput
  readonly background: ColorInput
  readonly minRatio?: number
  readonly isLargeText?: boolean
  readonly includeApca?: boolean
  readonly minApcaLc?: number
}): ContrastCheckResult => {
  const minRatio = input.minRatio === undefined ? (input.isLargeText === true ? 3 : 4.5) : input.minRatio
  if (!Number.isFinite(minRatio) || minRatio < 1 || minRatio > 21) {
    return validationFailure(input.id, "minimum WCAG ratio must be finite and in [1, 21]", true)
  }
  const minApca = input.minApcaLc
  if (minApca !== undefined && (!Number.isFinite(minApca) || minApca < 0)) {
    return validationFailure(input.id, "minimum absolute APCA Lc must be finite and nonnegative", true)
  }
  const fg = parseColor(input.foreground)
  const bg = parseColor(input.background)
  if (!fg.ok) return validationFailure(input.id, `foreground: ${fg.reason}`, fg.malformed)
  if (!bg.ok) return validationFailure(input.id, `background: ${bg.reason}`, bg.malformed)
  if (bg.value.a.lo < 1) return validationFailure(input.id, "backdrop behind the translucent background is unknown", false)

  const effectiveFg = effective(fg.value, bg.value)
  const ratio = wcagContrastInterval(relativeLuminanceInterval(effectiveFg), relativeLuminanceInterval(bg.value))
  const apcaLc = input.includeApca === true || minApca !== undefined ? apcaContrastInterval(effectiveFg, bg.value) : undefined
  if (!isFiniteInterval(ratio) || (apcaLc !== undefined && !isFiniteInterval(apcaLc))) {
    return validationFailure(input.id, "interval arithmetic produced an invalid enclosure", false)
  }
  const measurements = { ratio, ...(apcaLc === undefined ? {} : { apcaLc }) }
  if (ratio.lo < minRatio) {
    const failed = ratio.hi < minRatio
    return {
      status: failed ? "failed" : "inconclusive",
      ...measurements,
      diagnostics: [
        {
          ruleId: "screenproof/color-contrast",
          severity: failed ? "error" : "inconclusive",
          location: input.id,
          message: `WCAG contrast interval [${ratio.lo.toFixed(2)}, ${ratio.hi.toFixed(2)}] ${failed ? "is below" : "straddles"} required ${minRatio}:1.`,
          proofLevel: failed ? "interval-proved" : "unverified",
        },
      ],
    }
  }

  if (minApca !== undefined && apcaLc !== undefined) {
    const minAbs = apcaLc.lo <= 0 && apcaLc.hi >= 0 ? 0 : Math.min(Math.abs(apcaLc.lo), Math.abs(apcaLc.hi))
    if (minAbs < minApca) {
      const fgChoices = colorSamples(input.foreground, fg.value)
      const bgChoices = colorSamples(input.background, bg.value)
      const counterexample = fgChoices.flatMap((f) => bgChoices.map((b) => ({ f, b }))).find(({ f, b }) => maxAbs(apcaContrastInterval(effective(f, b), b)) < minApca)
      const failed = maxAbs(apcaLc) < minApca || counterexample !== undefined
      const message = failed
        ? `Opt-in APCA found a color pair below the required |Lc| of ${minApca}.`
        : `Opt-in APCA Lc interval [${apcaLc.lo.toFixed(1)}, ${apcaLc.hi.toFixed(1)}] cannot establish |Lc| of at least ${minApca}.`
      return {
        status: failed ? "failed" : "inconclusive",
        ...measurements,
        diagnostics: [
          {
            ruleId: "screenproof/color-apca",
            severity: failed ? "error" : "inconclusive",
            location: input.id,
            message,
            proofLevel: failed ? "interval-proved" : "unverified",
            ...(counterexample !== undefined && typeof input.foreground !== "string" && typeof input.background !== "string"
              ? { counterexample: JSON.stringify({ foreground: showColor(counterexample.f), background: showColor(counterexample.b) }) }
              : {}),
          },
        ],
      }
    }
  }

  return {
    status: "proved",
    ...measurements,
    diagnostics: [],
    receipt: mintEngineReceipt({
      ruleId: "screenproof/color-contrast",
      engine: "interval",
      status: "proved",
      queryDigest: computeDigest(JSON.stringify({ check: "srgb-wcag-apca", id: input.id, foreground: fg.value, background: bg.value, minRatio, minApca, ...measurements })),
      assertionCount: minApca === undefined ? 1 : 2,
    }),
  }
}

/** Machado (2009) severity-1.0 RGB simulation matrices for CVD checks. */
export type CvdKind = "protanopia" | "deuteranopia" | "tritanopia"

const MACHADO_MATRICES: Readonly<Record<CvdKind, readonly [readonly [number, number, number], readonly [number, number, number], readonly [number, number, number]]>> = {
  protanopia: [
    [0.152286, 1.052583, -0.204868],
    [0.114503, 0.786281, 0.099216],
    [-0.003882, -0.048116, 1.051998],
  ],
  deuteranopia: [
    [0.367322, 0.860646, -0.227968],
    [0.280085, 0.672501, 0.047413],
    [-0.01182, 0.04294, 0.968881],
  ],
  tritanopia: [
    [1.255528, -0.076749, -0.178779],
    [-0.078411, 0.930809, 0.147602],
    [0.004733, 0.691367, 0.3039],
  ],
}

/** Apply a Machado (2009) CVD simulation matrix (in linear RGB) to an outward-rounded color interval. */
export const simulateCvdInterval = (c: RgbaInterval, kind: CvdKind): RgbaInterval => {
  const m = MACHADO_MATRICES[kind]
  const applyRow = (row: readonly [number, number, number]): Interval => {
    const sum = intervalAdd(intervalAdd(intervalMul(c.r, decimal(row[0])), intervalMul(c.g, decimal(row[1]))), intervalMul(c.b, decimal(row[2])))
    return intervalClamp(sum, 0, 1)
  }
  return { r: applyRow(m[0]), g: applyRow(m[1]), b: applyRow(m[2]), a: c.a }
}

const toLinearRgb = (c: RgbaInterval): RgbaInterval => ({
  r: linearizeInterval(c.r),
  g: linearizeInterval(c.g),
  b: linearizeInterval(c.b),
  a: c.a,
})

const colorDistanceInterval = (a: RgbaInterval, b: RgbaInterval): Interval => {
  const d = (x: Interval, y: Interval): Interval => {
    const diff = intervalSub(x, y)
    const sq = intervalMul(diff, diff)
    if (diff.lo <= 0 && diff.hi >= 0) return interval(0, sq.hi)
    return interval(Math.max(0, sq.lo), sq.hi)
  }
  // Fixed channel weights sum to 9, so the normalized distance lies in [0, 1].
  const sum = intervalAdd(intervalAdd(intervalScale(d(a.r, b.r), 2), intervalScale(d(a.g, b.g), 4)), intervalScale(d(a.b, b.b), 3))
  return rationalPower(intervalDiv(sum, pointInterval(9)), 1, 2)
}

/** Pair of UI state colors checked for CVD non-color-dependence. */
export interface CvdStatePair {
  readonly id: string
  readonly colorA: ColorInput
  readonly colorB: ColorInput
  /** True when states are also differentiated by icon, text label, shape, or pattern. */
  readonly hasNonColorIndicator?: boolean
}

/** Verify paired states remain distinguishable under Protanopia, Deuteranopia, and Tritanopia unless a non-color indicator exists. */
export const checkCvdNonDependence = (
  pairs: readonly CvdStatePair[],
  minDistance = 0.25
): { readonly ok: boolean; readonly diagnostics: readonly RuleDiagnostic[]; readonly receipt?: EngineReceipt } => {
  const diagnostics: RuleDiagnostic[] = []
  let assertions = 0
  const kinds: readonly CvdKind[] = ["protanopia", "deuteranopia", "tritanopia"]

  if (!Number.isFinite(minDistance) || minDistance < 0) {
    return {
      ok: false,
      diagnostics: [
        {
          ruleId: "screenproof/cvd-non-dependence",
          severity: "error",
          location: "minDistance",
          message: "Minimum CVD distance must be finite and nonnegative.",
          proofLevel: "unverified",
        },
      ],
    }
  }

  for (const pair of pairs) {
    if (pair.hasNonColorIndicator === true) continue
    const ca = parseColor(pair.colorA)
    const cb = parseColor(pair.colorB)
    if (!ca.ok || !cb.ok || ca.value.a.lo < 1 || cb.value.a.lo < 1) {
      const invalid = (!ca.ok && ca.malformed) || (!cb.ok && cb.malformed)
      const reason = !ca.ok ? ca.reason : !cb.ok ? cb.reason : "unknown backdrop behind a translucent color"
      diagnostics.push({
        ruleId: "screenproof/cvd-non-dependence",
        severity: invalid ? "error" : "inconclusive",
        location: pair.id,
        message: `CVD check for '${pair.id}' could not evaluate the model (${reason}).`,
        proofLevel: "unverified",
      })
      continue
    }
    const linA = toLinearRgb(ca.value)
    const linB = toLinearRgb(cb.value)
    for (const kind of kinds) {
      assertions += 1
      const sa = simulateCvdInterval(linA, kind)
      const sb = simulateCvdInterval(linB, kind)
      const dist = colorDistanceInterval(sa, sb)
      if (!isFiniteInterval(dist) || dist.lo < minDistance) {
        const failed = isFiniteInterval(dist) && dist.hi < minDistance
        diagnostics.push({
          ruleId: "screenproof/cvd-non-dependence",
          severity: failed ? "error" : "inconclusive",
          location: `${pair.id}:${kind}`,
          message: `Distance [${dist.lo.toFixed(3)}, ${dist.hi.toFixed(3)}] under ${kind} ${failed ? "is below" : "cannot establish"} required distance ${minDistance}.`,
          proofLevel: failed ? "interval-proved" : "unverified",
        })
      }
    }
  }

  const ok = diagnostics.length === 0
  return {
    ok,
    diagnostics,
    receipt:
      ok && assertions > 0
        ? mintEngineReceipt({
            ruleId: "screenproof/cvd-non-dependence",
            engine: "interval",
            status: "proved",
            queryDigest: computeDigest(JSON.stringify({ check: "machado-cvd-1.0", pairs, minDistance })),
            assertionCount: assertions,
          })
        : undefined,
  }
}
