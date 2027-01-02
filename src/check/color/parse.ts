import type { CssColor } from "lightningcss"
import { typedValue } from "../../lang/css/declaration"
import { cssEngine, missingCssParser } from "../../lang/css/engine"
import { componentValues, cssText, isIdent, isSymbol, matchingEnd, trimCss, type CssToken } from "../../lang/css/tokens"
import { interval, intervalClamp, intervalDiv, intervalHull, intervalMul, isFiniteInterval, nextDown, nextUp, pointInterval, type Interval } from "../layout/interval"
import { cylindricalChannels, hueDegrees, unitInterval, type Channel } from "./cylindrical"
import { cssNamedColor } from "./names"
import { oklabChannels, polar } from "./oklab"
import { decimal } from "./power"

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

/** The adjacent doubles of a decimal enclose its real value. */
const encloseDecimal = (lexeme: string): Interval | undefined => {
  const value = Number(lexeme)
  if (!Number.isFinite(value)) return undefined
  const [mantissa = "", exponent = "0"] = lexeme.toLowerCase().split("e")
  const [integer = "", fraction = ""] = mantissa.split(".")
  // The decimal is an integer when its power of ten divides the digits.
  const shift = fraction.length - Number(exponent)
  const exact = value === 0 ? shift < 300 : Number.isSafeInteger(value) && shift < 300 && (shift <= 0 || BigInt(`${integer}${fraction}`) % 10n ** BigInt(shift) === 0n)
  return exact ? pointInterval(value) : interval(nextDown(value), nextUp(value))
}

interface Component {
  /** CSS Color 4 treats a missing component as zero when the color is rendered directly. */
  readonly amount: Interval
  readonly unit: string
}

/** The plain numeric components of one color function, or undefined when a component needs evaluation. */
const plainComponents = (tokens: readonly CssToken[]): readonly Component[] | undefined => {
  const out: Component[] = []
  for (let i = 0; i < tokens.length; i += 1) {
    const token = tokens[i]!
    if (token.kind === "space" || token.value === "," || token.value === "/") continue
    if (isIdent(token, "none")) out.push({ amount: pointInterval(0), unit: "" })
    else {
      const amount = token.kind === "number" ? encloseDecimal(token.value) : undefined
      if (amount === undefined) return undefined
      const next = tokens[i + 1]
      const unit = next?.gap !== true && (next?.kind === "ident" || next?.value === "%") ? next.value.toLowerCase() : ""
      if (unit !== "") i += 1
      out.push({ amount, unit })
    }
  }
  return out
}

const channel = ({ amount, unit }: Component, scale: number): Channel => ({ bounds: amount, scale: unit === "%" ? 100 : scale })
const fail = (reason: string, malformed: boolean): ParsedColor => ({ ok: false, malformed, reason })

/** lightningcss rounds sRGB results to 8 bits. The half-step and a 32-bit error margin enclose the computed channel. */
const roundedChannel = (byte: number): Interval => intervalClamp(interval((byte - 0.5001) / 255, (byte + 0.5001) / 255), 0, 1)

const computedColor = (color: CssColor, input: string): ParsedColor => {
  if (typeof color === "string") return fail(`CSS system color '${input}' depends on the browser`, false)
  if (color.type === "currentcolor") return fail("unresolved CSS color keyword 'currentcolor'", false)
  if (color.type === "light-dark") return fail(`'${input}' depends on the used color scheme`, false)
  if (color.type === "rgb") {
    const alpha = color.alpha === 1 || color.alpha === 0 ? pointInterval(color.alpha) : roundedChannel(color.alpha * 255)
    return fromChannels([...[color.r, color.g, color.b].map(roundedChannel), alpha])
  }
  // A missing component arrives as NaN and renders as zero.
  const near = (raw: number): Interval => {
    const value = Number.isNaN(raw) ? 0 : raw
    return interval(value - Math.abs(value) * 1e-6 - 1e-7, value + Math.abs(value) * 1e-6 + 1e-7)
  }
  if (color.type === "srgb") {
    const channels = [color.r, color.g, color.b]
    if (channels.some((value) => value < 0 || value > 1)) return fail(`color '${input}' requires gamut mapping`, false)
    return fromChannels([...channels, color.alpha].map((value) => intervalClamp(near(value), 0, 1)))
  }
  // CSS Color 4 changed the rec2020 transfer function, so browser versions show different colors.
  if (color.type === "rec2020") return fail(`color space 'rec2020' in '${input}' has a transfer function that differs between browser versions`, false)
  if (color.type !== "oklab" && color.type !== "oklch") return convertedColor(input)
  const [x, y] = color.type === "oklab" ? [near(color.a), near(color.b)] : polar(near(color.c), near(color.h))
  return perceptual(near(color.l), x, y, color.alpha === 1 ? pointInterval(1) : near(color.alpha), input)
}

/** lightningcss converts in 32-bit arithmetic with its own matrix digits. Each step has a relative error near 1e-7, and
 * the transfer function multiplies an error near black by at most 12.92. This margin encloses the conversion and the
 * different matrix digits of browsers. */
const conversionMargin = 1e-4

/** Convert a color of a wide or device-independent space with the relative color syntax of the typed parser. */
const convertedColor = (input: string): ParsedColor => {
  const color = typedValue("color", `color(from ${input} srgb r g b / alpha)`)
  if (typeof color !== "object" || color.type !== "srgb") return fail(`color '${input}' needs a conversion to sRGB`, false)
  const channels = [color.r, color.g, color.b].map((value) => (Number.isNaN(value) ? 0 : value))
  // A color on the gamut boundary can round to either side. Gamut mapping then moves it by less than the margin.
  if (channels.some((value) => value < -conversionMargin || value > 1 + conversionMargin)) return fail(`color '${input}' requires gamut mapping`, false)
  const alpha = color.alpha === 1 || color.alpha === 0 ? pointInterval(color.alpha) : interval(color.alpha - 1e-6, color.alpha + 1e-6)
  return fromChannels([...channels.map((value) => interval(value - conversionMargin, value + conversionMargin)), alpha].map((value) => intervalClamp(value, 0, 1)))
}

const perceptual = (lightness: Interval, a: Interval, b: Interval, alpha: Interval, input: string): ParsedColor => {
  const channels = oklabChannels(lightness, a, b)
  return channels === undefined ? fail(`color '${input}' requires gamut mapping or cannot be shown to be in gamut`, false) : fromChannels([...channels, intervalClamp(alpha, 0, 1)])
}

const functionColor = (name: string, components: readonly Component[], input: string): ParsedColor | undefined => {
  const [first, second, third, last] = components
  if (first === undefined || second === undefined || third === undefined || components.length > 4) return undefined
  const alpha = last === undefined ? pointInterval(1) : unitInterval(channel(last, 1))
  if (name === "rgb" || name === "rgba") return fromChannels([...[first, second, third].map((item) => unitInterval(channel(item, 255))), alpha])
  if (name === "hsl" || name === "hsla" || name === "hwb") {
    const channels = cylindricalChannels(name === "hwb" ? "hwb" : "hsl", hueDegrees(first.amount, first.unit), channel(second, 100), channel(third, 100))
    return channels === undefined ? fail(`cylindrical color '${input}' may require gamut mapping`, false) : fromChannels([...channels, alpha])
  }
  if (name !== "oklab" && name !== "oklch") return undefined
  const lightness = unitInterval(channel(first, 1))
  const chroma = (item: Component): Interval => (item.unit === "%" ? intervalMul(intervalDiv(item.amount, pointInterval(100)), decimal(0.4)) : item.amount)
  if (name === "oklab") return perceptual(lightness, chroma(second), chroma(third), alpha, input)
  const hull = hueDegrees(third.amount, third.unit).reduce(intervalHull)
  return perceptual(lightness, ...polar(interval(Math.max(0, chroma(second).lo), Math.max(0, chroma(second).hi)), hull), alpha, input)
}

const readFunction = (tokens: readonly CssToken[], input: string): ParsedColor | undefined => {
  const name = tokens[0]?.value.toLowerCase()
  if (name === undefined || matchingEnd(tokens, 1) !== tokens.length - 1) return undefined
  const body = trimCss(tokens.slice(2, -1))
  const srgb = name === "color" && isIdent(body[0], "srgb")
  if (body.some((token) => token.kind === "number" && !Number.isFinite(Number(token.value)))) return fail(`color '${input}' has a number outside the finite range`, true)
  const components = plainComponents(srgb ? body.slice(1) : body)
  if (components === undefined) return undefined
  if (!srgb) return functionColor(name, components, input)
  const values = components.map((item) => channel(item, 1))
  if (values.slice(0, 3).some(({ bounds, scale }) => bounds.lo < 0 || bounds.hi > scale))
    return fail("color(srgb ...) requires gamut mapping or cannot be shown to be in gamut", false)
  return values.length < 3 || values.length > 4 ? undefined : fromChannels(values.map(unitInterval))
}

const srgbFunctions = new Set(["rgb", "rgba", "hsl", "hsla", "hwb"])
const isSrgbFunction = (tokens: readonly CssToken[]): boolean => {
  const name = tokens[0]?.kind === "ident" && isSymbol(tokens[1], "(") ? tokens[0].value.toLowerCase() : ""
  return srgbFunctions.has(name) || (name === "color" && isIdent(trimCss(tokens.slice(2))[0], "srgb"))
}

const hexColor = (digits: string): ParsedColor | undefined => {
  const values = Array.from(digits, (digit) => Number(`0x${digit}`))
  if (![3, 4, 6, 8].includes(digits.length) || !values.every(Number.isInteger)) return undefined
  const bytes = digits.length <= 4 ? values.map((value) => value * 17) : values.flatMap((value, index) => (index % 2 === 0 ? [value * 16 + values[index + 1]!] : []))
  return fromChannels(bytes.map((byte) => unitInterval({ bounds: pointInterval(byte), scale: 255 })))
}

/** Parse a static CSS color, or a numeric channel interval. Text other than hex and names needs the CSS parser. */
export const parseColor = (input: ColorInput): ParsedColor => {
  if (typeof input !== "string") {
    if (input === null || typeof input !== "object") return fail("expected an RGBA color", true)
    const channels: unknown[] = [input.r, input.g, input.b, input.a]
    const points = channels.every((c): c is number => typeof c === "number" && Number.isFinite(c)) ? channels.map(pointInterval) : undefined
    const bounds = points ?? (channels.every(isInterval) ? channels : undefined)
    if (bounds !== undefined && bounds.every((c) => c.lo >= 0 && c.hi <= 1)) return fromChannels(bounds)
    return fail("RGBA channels must all be finite numbers or finite, ordered intervals in [0, 1]", true)
  }
  const authored = componentValues(input)
  if (authored === undefined) return fail(`'${input}' is not one CSS value`, true)
  const named = cssNamedColor(cssText(authored).toLowerCase())
  const tokens = named === undefined ? authored : (componentValues(named) ?? [])
  const text = cssText(tokens).toLowerCase()
  if (text === "transparent") return fromChannels(Array<Interval>(4).fill(pointInterval(0)))
  if (text === "currentcolor" || text === "inherit" || text === "unknown") return fail(`unresolved CSS color keyword '${text}'`, false)
  if (isSymbol(tokens[0], "#")) return (tokens.length === 2 ? hexColor(tokens[1]!.value) : undefined) ?? fail(`invalid hex color '${input}'`, true)
  if (cssEngine() === undefined) return fail(`cannot read color '${input}': ${missingCssParser}`, false)
  const typed = typedValue("color", text)
  if (typed === undefined) return isSrgbFunction(tokens) ? fail(`invalid sRGB syntax '${input}'`, true) : fail(`unsupported color format '${input}'`, false)
  return (typeof typed === "object" && typed.type !== "light-dark" ? readFunction(tokens, input) : undefined) ?? computedColor(typed, input)
}
