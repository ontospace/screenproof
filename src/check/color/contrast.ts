// lemmascript-exempt(io-adapter): P14 WCAG 2.1/2.2 contrast (default), opt-in APCA, and Machado CVD checks using outward-rounded interval arithmetic.
import type { RuleDiagnostic } from "../../kernel/types"
import { computeDigest, mintEngineReceipt } from "../../receipt"
import type { EngineReceipt } from "../../receipt"
import {
  interval,
  intervalAdd,
  intervalClamp,
  intervalDiv,
  intervalHull,
  intervalMul,
  intervalPowNonNeg,
  intervalScale,
  intervalSqrt,
  intervalSub,
  pointInterval,
} from "../layout/interval"
import type { Interval } from "../layout/interval"

/** Concrete sRGB color with channels in `[0, 1]` and optional alpha in `[0, 1]`. */
export interface RgbaColor {
  readonly r: number
  readonly g: number
  readonly b: number
  readonly a: number
}

/** Outward-rounded sRGB color interval for conservative compositing and dynamic/animated colors. */
export interface RgbaInterval {
  readonly r: Interval
  readonly g: Interval
  readonly b: Interval
  readonly a: Interval
}

/** Input accepted by color contrast and CVD verifiers. */
export type ColorInput = string | RgbaColor | RgbaInterval | "currentColor" | "unknown"

/** Parse `#rgb`, `#rgba`, `#rrggbb`, `#rrggbbaa`, `rgb()`, or `rgba()` into normalized `[0, 1]` RGBA. */
export const parseColor = (input: ColorInput): { readonly ok: true; readonly value: RgbaInterval } | { readonly ok: false; readonly reason: string } => {
  if (input === "currentColor" || input === "unknown") return { ok: false, reason: `unresolved color token '${input}'` }
  if (typeof input !== "string") {
    if ("r" in input && typeof input.r === "number") {
      return {
        ok: true,
        value: {
          r: pointInterval(Math.max(0, Math.min(1, input.r))),
          g: pointInterval(Math.max(0, Math.min(1, input.g as number))),
          b: pointInterval(Math.max(0, Math.min(1, input.b as number))),
          a: pointInterval(Math.max(0, Math.min(1, input.a as number))),
        },
      }
    }
    const iv = input as RgbaInterval
    return {
      ok: true,
      value: {
        r: intervalClamp(iv.r, 0, 1),
        g: intervalClamp(iv.g, 0, 1),
        b: intervalClamp(iv.b, 0, 1),
        a: intervalClamp(iv.a, 0, 1),
      },
    }
  }
  const s = input.trim().toLowerCase()
  if (s === "currentcolor" || s === "transparent" || s === "inherit" || s === "unknown") {
    if (s === "transparent") return { ok: true, value: { r: pointInterval(0), g: pointInterval(0), b: pointInterval(0), a: pointInterval(0) } }
    return { ok: false, reason: `unresolved CSS color keyword '${s}'` }
  }
  if (s.startsWith("#")) {
    const hex = s.slice(1)
    if (!/^[0-9a-f]+$/i.test(hex)) return { ok: false, reason: `invalid hex color '${input}'` }
    if (hex.length === 3 || hex.length === 4) {
      const r = Number.parseInt(hex[0]! + hex[0]!, 16) / 255
      const g = Number.parseInt(hex[1]! + hex[1]!, 16) / 255
      const b = Number.parseInt(hex[2]! + hex[2]!, 16) / 255
      const a = hex.length === 4 ? Number.parseInt(hex[3]! + hex[3]!, 16) / 255 : 1
      return { ok: true, value: { r: pointInterval(r), g: pointInterval(g), b: pointInterval(b), a: pointInterval(a) } }
    }
    if (hex.length === 6 || hex.length === 8) {
      const r = Number.parseInt(hex.slice(0, 2), 16) / 255
      const g = Number.parseInt(hex.slice(2, 4), 16) / 255
      const b = Number.parseInt(hex.slice(4, 6), 16) / 255
      const a = hex.length === 8 ? Number.parseInt(hex.slice(6, 8), 16) / 255 : 1
      return { ok: true, value: { r: pointInterval(r), g: pointInterval(g), b: pointInterval(b), a: pointInterval(a) } }
    }
    return { ok: false, reason: `invalid hex color '${input}'` }
  }
  const fnMatch = /^rgba?\(([^)]+)\)$/.exec(s)
  if (fnMatch !== null) {
    const parts = fnMatch[1]!
      .split(/[,/]/)
      .map((p) => p.trim())
      .filter((p) => p.length > 0)
    if (parts.length < 3 || parts.length > 4) return { ok: false, reason: `invalid rgb/rgba syntax '${input}'` }
    const nums = parts.map((p, idx) => {
      const n = Number.parseFloat(p)
      if (p.endsWith("%")) return n / 100
      return idx < 3 ? n / 255 : n
    })
    if (nums.some((n) => !Number.isFinite(n))) return { ok: false, reason: `non-numeric channel in '${input}'` }
    const r = nums[0]!
    const g = nums[1]!
    const b = nums[2]!
    const a = nums[3] ?? 1
    return {
      ok: true,
      value: {
        r: pointInterval(Math.max(0, Math.min(1, r))),
        g: pointInterval(Math.max(0, Math.min(1, g))),
        b: pointInterval(Math.max(0, Math.min(1, b))),
        a: pointInterval(Math.max(0, Math.min(1, a))),
      },
    }
  }
  return { ok: false, reason: `unsupported color format '${input}'` }
}

/** Outward-rounded sRGB-to-linear transfer function (WCAG 2.x threshold `0.04045`). */
const linearizeScalar = (c: number): Interval => {
  const x = Math.max(0, Math.min(1, c))
  if (x <= 0.04045) return intervalDiv(pointInterval(x), pointInterval(12.92))
  const shifted = intervalDiv(intervalAdd(pointInterval(x), pointInterval(0.055)), pointInterval(1.055))
  return intervalPowNonNeg(shifted, 2.4)
}

/** Outward-rounded monotonic sRGB linearization over a channel interval. */
export const linearizeInterval = (ch: Interval): Interval => {
  const loIv = linearizeScalar(ch.lo)
  const hiIv = linearizeScalar(ch.hi)
  return intervalClamp(intervalHull(loIv, hiIv), 0, 1)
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
  const r = intervalScale(linearizeInterval(c.r), 0.2126)
  const g = intervalScale(linearizeInterval(c.g), 0.7152)
  const b = intervalScale(linearizeInterval(c.b), 0.0722)
  return intervalClamp(intervalAdd(intervalAdd(r, g), b), 0, 1)
}

/** Outward-rounded WCAG 2.1/2.2 contrast ratio interval `[minRatio, maxRatio]`. */
export const wcagContrastInterval = (l1: Interval, l2: Interval): Interval => {
  const lighter = interval(Math.max(l1.lo, l2.lo), Math.max(l1.hi, l2.hi))
  const darker = interval(Math.min(l1.lo, l2.lo), Math.min(l1.hi, l2.hi))
  const raw = intervalDiv(intervalAdd(lighter, pointInterval(0.05)), intervalAdd(darker, pointInterval(0.05)))
  return interval(Math.max(1, raw.lo), Math.max(1, raw.hi))
}

/** Opt-in WCAG 3.0 APCA perceptual contrast (`Lc` signed interval, 0.0.98G-4g constants). */
export const apcaContrastInterval = (fg: RgbaInterval, bg: RgbaInterval): Interval => {
  const apcaY = (c: RgbaInterval): Interval => {
    const r = intervalScale(intervalPowNonNeg(c.r, 2.4), 0.2126729)
    const g = intervalScale(intervalPowNonNeg(c.g, 2.4), 0.7151522)
    const b = intervalScale(intervalPowNonNeg(c.b, 2.4), 0.072175)
    const y = intervalAdd(intervalAdd(r, g), b)
    const softClamp = (v: number): number => (v < 0.022 ? v + Math.pow(0.022 - v, 1.414) : v)
    return interval(softClamp(Math.max(0, y.lo)), softClamp(Math.max(0, y.hi)))
  }
  const calc = (yt: number, yb: number): number => {
    if (Math.abs(yb - yt) < 0.0005) return 0
    if (yb > yt) {
      const sapc = (Math.pow(yb, 0.56) - Math.pow(yt, 0.57)) * 1.14
      return sapc < 0.1 ? 0 : (sapc - 0.027) * 100
    }
    const sapc = (Math.pow(yb, 0.65) - Math.pow(yt, 0.62)) * 1.14
    return sapc > -0.1 ? 0 : (sapc + 0.027) * 100
  }
  const ytIv = apcaY(fg)
  const ybIv = apcaY(bg)
  const corners = [calc(ytIv.lo, ybIv.lo), calc(ytIv.lo, ybIv.hi), calc(ytIv.hi, ybIv.lo), calc(ytIv.hi, ybIv.hi)]
  return interval(Math.min(...corners), Math.max(...corners))
}

/** Result of P14 contrast verification. */
export interface ContrastCheckResult {
  readonly status: "proved" | "failed" | "inconclusive"
  readonly ratio: Interval
  readonly apcaLc?: Interval
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
}

/**
 * P14: Legally normative WCAG 2.1/2.2 contrast verifier (default in `a11yStrict`) with opt-in APCA.
 * Uses outward-rounded interval arithmetic for conservative alpha compositing and returns `inconclusive` when backdrop or `currentColor` is unknown.
 */
export const checkContrast = (input: {
  readonly id: string
  readonly foreground: ColorInput
  readonly background: ColorInput
  readonly minRatio?: number
  readonly isLargeText?: boolean
  readonly includeApca?: boolean
  readonly minApcaLc?: number
}): ContrastCheckResult => {
  const minRatio = input.minRatio ?? (input.isLargeText === true ? 3.0 : 4.5)
  const fg = parseColor(input.foreground)
  const bg = parseColor(input.background)
  if (!fg.ok || !bg.ok || bg.value.a.lo < 1) {
    const reason = !fg.ok ? `foreground: ${fg.reason}` : !bg.ok ? `background: ${bg.reason}` : `background: translucent or transparent backdrop (alpha ${bg.value.a.lo})`
    return {
      status: "inconclusive",
      ratio: interval(1, 21),
      diagnostics: [
        {
          ruleId: "screenproof/color-contrast",
          severity: "inconclusive",
          location: input.id,
          message: `Contrast check for '${input.id}' is inconclusive (${reason}).`,
          proofLevel: "interval-proved",
        },
      ],
    }
  }
  const effectiveFg = fg.value.a.lo < 1 ? compositeOverInterval(fg.value, bg.value) : fg.value
  const lf = relativeLuminanceInterval(effectiveFg)
  const lb = relativeLuminanceInterval(bg.value)
  const ratio = wcagContrastInterval(lf, lb)
  const apcaLc = input.includeApca === true || input.minApcaLc !== undefined ? apcaContrastInterval(effectiveFg, bg.value) : undefined
  const diagnostics: RuleDiagnostic[] = []

  if (ratio.hi < minRatio) {
    diagnostics.push({
      ruleId: "screenproof/color-contrast",
      severity: "error",
      location: input.id,
      message: `WCAG contrast [${ratio.lo.toFixed(2)}, ${ratio.hi.toFixed(2)}] is below required ${minRatio}:1.`,
      proofLevel: "interval-proved",
    })
    return { status: "failed", ratio, ...(apcaLc !== undefined ? { apcaLc } : {}), diagnostics }
  }
  if (ratio.lo < minRatio) {
    diagnostics.push({
      ruleId: "screenproof/color-contrast",
      severity: "inconclusive",
      location: input.id,
      message: `WCAG contrast interval [${ratio.lo.toFixed(2)}, ${ratio.hi.toFixed(2)}] straddles required ${minRatio}:1.`,
      proofLevel: "interval-proved",
    })
    return { status: "inconclusive", ratio, ...(apcaLc !== undefined ? { apcaLc } : {}), diagnostics }
  }
  if (input.minApcaLc !== undefined && apcaLc !== undefined) {
    const minAbsApcaLc = apcaLc.lo <= 0 && apcaLc.hi >= 0 ? 0 : Math.min(Math.abs(apcaLc.lo), Math.abs(apcaLc.hi))
    if (minAbsApcaLc < input.minApcaLc) {
      diagnostics.push({
        ruleId: "screenproof/color-apca",
        severity: "error",
        location: input.id,
        message: `Opt-in APCA Lc interval [${apcaLc.lo.toFixed(1)}, ${apcaLc.hi.toFixed(1)}] has worst-case |Lc|=${minAbsApcaLc.toFixed(1)} below |${input.minApcaLc}|.`,
        proofLevel: "interval-proved",
      })
      return { status: "failed", ratio, apcaLc, diagnostics }
    }
  }

  return {
    status: "proved",
    ratio,
    ...(apcaLc !== undefined ? { apcaLc } : {}),
    diagnostics: [],
    receipt: mintEngineReceipt({
      ruleId: "screenproof/color-contrast",
      engine: "interval",
      status: "proved",
      queryDigest: computeDigest(`contrast:${input.id}:${ratio.lo}:${ratio.hi}`),
      assertionCount: 1,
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
    const sum = intervalAdd(intervalAdd(intervalScale(c.r, row[0]), intervalScale(c.g, row[1])), intervalScale(c.b, row[2]))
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
  // Normalized redmean-weighted Euclidean distance in [0, 1] space (max weights sum = 9).
  const sum = intervalAdd(intervalAdd(intervalScale(d(a.r, b.r), 2), intervalScale(d(a.g, b.g), 4)), intervalScale(d(a.b, b.b), 3))
  return intervalSqrt(intervalDiv(sum, pointInterval(9)))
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

  for (const pair of pairs) {
    if (pair.hasNonColorIndicator === true) {
      assertions += 1
      continue
    }
    const ca = parseColor(pair.colorA)
    const cb = parseColor(pair.colorB)
    if (!ca.ok || !cb.ok) {
      diagnostics.push({
        ruleId: "screenproof/cvd-non-dependence",
        severity: "inconclusive",
        location: pair.id,
        message: `CVD check for '${pair.id}' is inconclusive due to unresolved color token.`,
        proofLevel: "interval-proved",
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
      if (dist.lo < minDistance) {
        diagnostics.push({
          ruleId: "screenproof/cvd-non-dependence",
          severity: "error",
          location: `${pair.id}:${kind}`,
          message: `States in '${pair.id}' are indistinguishable under ${kind} (distance [${dist.lo.toFixed(3)}, ${dist.hi.toFixed(3)}] < ${minDistance}) with no non-color indicator.`,
          proofLevel: "interval-proved",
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
            queryDigest: computeDigest(`cvd:${assertions}`),
            assertionCount: assertions,
          })
        : undefined,
  }
}
