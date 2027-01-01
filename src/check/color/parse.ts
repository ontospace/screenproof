import { parseCylindrical } from "./cylindrical"
import { cssNamedColor } from "./names"
import { interval, intervalClamp, intervalDiv, isFiniteInterval, nextDown, nextUp, pointInterval, type Interval } from "../layout/interval"

/** Concrete sRGB color with channels and alpha in [0, 1]. */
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

export type ColorInput = string | RgbaColor | RgbaInterval

type ParsedColor = { readonly ok: true; readonly value: RgbaInterval } | { readonly ok: false; readonly reason: string; readonly malformed: boolean }

const fromChannels = (channels: readonly Interval[]): ParsedColor => ({
  ok: true,
  value: { r: channels[0]!, g: channels[1]!, b: channels[2]!, a: channels[3] ?? pointInterval(1) },
})

const isInterval = (value: unknown): value is Interval =>
  typeof value === "object" &&
  value !== null &&
  "lo" in value &&
  "hi" in value &&
  typeof value.lo === "number" &&
  typeof value.hi === "number" &&
  isFiniteInterval({ lo: value.lo, hi: value.hi })

const normalize = (value: Interval, scale: number): Interval => {
  if (value.hi <= 0) return pointInterval(0)
  if (value.lo >= scale) return pointInterval(1)
  return intervalClamp(scale === 1 ? value : intervalDiv(value, pointInterval(scale)), 0, 1)
}

const cssTrim = (str: string): string => str.replace(/^[\t\n\f\r ]+|[\t\n\f\r ]+$/g, "")
const cssWhitespace = /[\t\n\f\r ]+/
const cssNumber = /^[+-]?(\d+|\d*\.\d+)(?:e([+-]?\d+))?(%)?$/

/** Parse a single complete CSS number token. The adjacent doubles enclose its real decimal value. */
const parseChannel = (token: string, numberScale: number, missingAllowed: boolean): { readonly bounds: Interval; readonly scale: number } | undefined => {
  // CSS Color 4 treats a missing component as zero when the color is rendered directly.
  if (missingAllowed && token === "none") return { bounds: pointInterval(0), scale: numberScale }
  const match = cssNumber.exec(token)
  if (match?.[0] !== token) return undefined
  const percentage = match[3] !== undefined
  const value = Number(percentage ? token.slice(0, -1) : token)
  if (!Number.isFinite(value)) return undefined
  const [integer = "", fractional = ""] = match[1]!.split(".")
  const significant = (integer + fractional).replace(/^0+/, "")
  const withoutTrailingZeroes = significant.replace(/0+$/, "")
  const decimalExponent = Number(match[2] ?? 0) - fractional.length + significant.length - withoutTrailingZeroes.length
  const exact = significant.length === 0 || (decimalExponent >= 0 && withoutTrailingZeroes.length + decimalExponent <= 15)
  const bounds = exact ? pointInterval(value) : interval(nextDown(value), nextUp(value))
  return { bounds, scale: percentage ? 100 : numberScale }
}

const legacyParts = (body: string): string[] | undefined => {
  const parts = body.split(",").map(cssTrim)
  if ((parts.length !== 3 && parts.length !== 4) || !parts.slice(0, 3).every((p) => p.endsWith("%") === parts[0]!.endsWith("%"))) return undefined
  return parts
}

const modernParts = (body: string): string[] | undefined => {
  const split = body.split("/").map(cssTrim)
  if (split.length > 2 || split[0] === undefined) return undefined
  const rgb = split[0].split(cssWhitespace)
  if (rgb.length !== 3) return undefined
  return split[1] === undefined ? rgb : [...rgb, split[1]]
}

/** Parse a static sRGB hex, functional rgb/rgba or color(srgb ...), or a numeric channel interval. */
export const parseColor = (input: ColorInput): ParsedColor => {
  if (typeof input !== "string") {
    if (input === null || typeof input !== "object") return { ok: false, malformed: true, reason: "expected an RGBA color" }
    const channels: unknown[] = [input.r, input.g, input.b, input.a]
    const points = channels.every((c): c is number => typeof c === "number" && Number.isFinite(c)) ? channels.map(pointInterval) : undefined
    const bounds = points ?? (channels.every(isInterval) ? channels : undefined)
    if (bounds !== undefined && bounds.every((c) => c.lo >= 0 && c.hi <= 1)) return fromChannels(bounds)
    return { ok: false, malformed: true, reason: "RGBA channels must all be finite numbers or finite, ordered intervals in [0, 1]" }
  }
  const raw = cssTrim(input).toLowerCase()
  const s = cssNamedColor(raw) ?? raw
  if (s === "transparent") return fromChannels(Array<Interval>(4).fill(pointInterval(0)))
  if (s === "currentcolor" || s === "inherit" || s === "unknown") return { ok: false, malformed: false, reason: `unresolved CSS color keyword '${s}'` }
  if (s.startsWith("#")) {
    const hex = s.slice(1)
    if (![3, 4, 6, 8].includes(hex.length) || /[^\da-f]/.test(hex)) return { ok: false, malformed: true, reason: `invalid hex color '${input}'` }
    const parts = hex.length <= 4 ? Array.from(hex, (digit) => digit.repeat(2)) : hex.match(/../g)!
    return fromChannels(parts.map((part) => normalize(pointInterval(Number.parseInt(part, 16)), 255)))
  }
  const rgb = /^rgba?\(([^()]*)\)$/.exec(s)
  const srgb = /^color\([\t\n\f\r ]*srgb[\t\n\f\r ]+([^()]*)\)$/.exec(s)
  const body = rgb?.[0] === s ? rgb[1] : srgb?.[0] === s ? srgb[1] : undefined
  if (body !== undefined) {
    const legacy = rgb !== null && body.includes(",")
    const parts = legacy ? legacyParts(body) : modernParts(body)
    const values = parts?.map((part, index) => parseChannel(part, srgb !== null || index === 3 ? 1 : 255, !legacy))
    if (values === undefined || values.some((v) => v === undefined)) {
      return { ok: false, malformed: true, reason: `invalid sRGB syntax '${input}'` }
    }
    if (srgb !== null && values.slice(0, 3).some((v) => v!.bounds.lo < 0 || v!.bounds.hi > v!.scale)) {
      return { ok: false, malformed: false, reason: "color(srgb ...) requires gamut mapping or cannot be shown to be in gamut" }
    }
    return fromChannels(values.map((v) => normalize(v!.bounds, v!.scale)))
  }
  const cylindrical = parseCylindrical(s, parseChannel, cssTrim)
  if (cylindrical?.kind === "value") return fromChannels(cylindrical.channels)
  if (cylindrical?.kind === "invalid") return { ok: false, malformed: true, reason: `invalid cylindrical sRGB syntax '${input}'` }
  if (cylindrical?.kind === "unsupported") return { ok: false, malformed: false, reason: `cylindrical color '${input}' may require gamut mapping` }
  return { ok: false, malformed: false, reason: `unsupported color format '${input}'` }
}
