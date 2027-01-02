import { typedValue } from "../../lang/css/declaration"
import { compositeOverInterval, parseColor, type ColorInput } from "../../check/color/contrast"
import { pointInterval } from "../../check/layout/interval"
import { cssWide, invalid, unknown, unset, valueOf, type CssValue, type Reading } from "./cascade"
import { cssText, cssWords, isSymbol, splitCss, tokenizeCss, type CssToken, type Declaration } from "./syntax"
import { cssValueText, sameWord, type StyleValues } from "./values"

const isCurrentColor = (token: CssToken): boolean => token.kind === "ident" && token.value.toLowerCase() === "currentcolor"
/** Whether a color needs the computed text color, alone or as an operand. */
export const usesCurrentColor = (color: string): boolean => tokenizeCss(color).some(isCurrentColor)
const withCurrentColor = (color: string, current: string): string => {
  const replacement = tokenizeCss(current)
  return cssText(tokenizeCss(color).flatMap((token) => (isCurrentColor(token) ? replacement : [token])))
}

export const singleColor = (tokens: readonly CssToken[]): Reading<string> => {
  const keyword = cssWide(tokens)
  if (keyword === "inherit") return valueOf("inherit")
  if (keyword === "initial") return valueOf("initial")
  if (keyword === "unset") return unset
  if (keyword !== undefined) return unknown(`color uses ${keyword}`)
  const raw = tokens.length === 1 && tokens[0]?.kind === "ident" ? tokens[0].value : cssValueText(tokens)
  if (raw.toLowerCase() === "currentcolor") return valueOf("currentcolor")
  const parsed = parseColor(raw)
  if (parsed.ok) return valueOf(raw)
  // A mix or a relative color can use the text color, which the reader of the property supplies.
  if (usesCurrentColor(raw)) {
    const sample = parseColor(withCurrentColor(raw, "black"))
    return sample.ok ? valueOf(raw) : unknown(`unsupported CSS paint '${raw}' (${sample.reason})`)
  }
  const functions = tokens.filter((token) => isSymbol(token, "(")).length
  if ((parsed.malformed && functions <= 1) || cssWords(tokens).length !== 1) return invalid
  return functions > 0 || typedValue("color", raw) !== undefined || raw.startsWith("-") ? unknown(`unsupported CSS paint '${raw}' (${parsed.reason})`) : invalid
}

interface BackgroundValue {
  readonly color: string
  readonly image: boolean
  readonly clipText: boolean
}

const background = (tokens: readonly CssToken[]): Reading<BackgroundValue> => {
  const wide = cssWide(tokens)
  if (wide === "inherit") return unknown("background is explicitly inherited from an unmodeled parent")
  if (wide === "initial" || wide === "unset") return unset
  if (wide !== undefined) return unknown(`background uses ${wide}`)
  // The typed parser does not read a mix that has currentcolor as an operand. A fixed color has the same grammar.
  const sample = (part: readonly CssToken[]): string => withCurrentColor(cssText(part), "black")
  const typed = typedValue("background", sample(tokens))
  if (typed === undefined) return unknown(`background shorthand '${cssValueText(tokens)}' needs CSS value and position resolution`)
  const last = splitCss(tokens, (token) => isSymbol(token, ",")).at(-1) ?? []
  const painted = cssWords(last).find((piece) => typedValue("color", sample(piece)) !== undefined)
  const color = painted === undefined ? valueOf("transparent") : singleColor(painted)
  if (color.kind !== "value") return color
  return valueOf({ color: color.value, image: typed.some((layer) => layer.image.type !== "none"), clipText: typed.some((layer) => layer.clip === "text") })
}

export const readBackgroundColor = (tokens: readonly CssToken[], declaration: Declaration): Reading<string> => {
  if (declaration.property !== "background") {
    const value = singleColor(tokens)
    return value.kind === "value" && value.value === "initial" ? valueOf("transparent") : value
  }
  const result = background(tokens)
  return result.kind === "value" ? valueOf(result.value.color) : result
}

export const readBackgroundImage = (tokens: readonly CssToken[], declaration: Declaration): Reading<boolean> => {
  if (declaration.property === "all") return readReset(tokens)
  if (declaration.property === "background") {
    const result = background(tokens)
    return result.kind === "value" ? valueOf(result.value.image) : result
  }
  if (sameWord(tokens, "none")) return valueOf(false)
  if (cssWide(tokens) !== undefined) return readReset(tokens)
  const layers = typedValue("background-image", cssText(tokens))
  return layers === undefined ? unknown(`cannot resolve background image '${cssValueText(tokens)}'`) : valueOf(layers.some((layer) => layer.type !== "none"))
}

const readReset = (tokens: readonly CssToken[]): Reading<never> => {
  const wide = cssWide(tokens)
  return wide === "initial" || wide === "unset" ? unset : unknown(`paint depends on '${cssValueText(tokens)}'`)
}

const readBackgroundClip = (tokens: readonly CssToken[], declaration: Declaration): Reading<boolean> => {
  if (declaration.property === "all") return readReset(tokens)
  if (declaration.property === "background") {
    const result = background(tokens)
    return result.kind === "value" ? valueOf(result.value.clipText) : result
  }
  if (cssWide(tokens) !== undefined) return readReset(tokens)
  const clips = typedValue("background-clip", cssText(tokens))
  return clips === undefined ? unknown(`cannot resolve background clip '${cssValueText(tokens)}'`) : valueOf(clips.includes("text"))
}

const readTokenValue = (tokens: readonly CssToken[]): Reading<string> => {
  const keyword = cssWide(tokens)
  if (keyword === "initial" || keyword === "unset") return unset
  if (keyword !== undefined) return unknown(`paint depends on '${keyword}'`)
  return valueOf(cssValueText(tokens).toLowerCase())
}

const paintNeutral = new Map([
  ["background-blend-mode", "normal"],
  ["mix-blend-mode", "normal"],
  ["filter", "none"],
  ["backdrop-filter", "none"],
  ["mask-image", "none"],
  ["-webkit-mask-image", "none"],
  ["-webkit-backdrop-filter", "none"],
  ["opacity", "1"],
  ["animation-name", "none"],
  ["transition-property", "none"],
  ["text-shadow", "none"],
  ["-webkit-text-stroke-width", "0px"],
])

const paintShorthands = new Map([
  ["animation-name", ["animation"]],
  ["transition-property", ["transition"]],
  ["mask-image", ["mask"]],
  ["-webkit-mask-image", ["-webkit-mask"]],
  ["-webkit-text-stroke-width", ["-webkit-text-stroke"]],
])

export const paintIssue = (values: StyleValues, root = false, ignoreMotion = false): string | undefined => {
  const image = values.read("background-image", ["background"], readBackgroundImage, root)
  if (image.kind === "unknown") return image.reason
  if (image.kind === "value" && image.value) return "background image or gradient changes painted contrast"
  const clip = values.read("background-clip", ["background"], readBackgroundClip, root)
  if (clip.kind === "unknown") return clip.reason
  if (clip.kind === "value" && clip.value) return "background is clipped to text"
  for (const [property, neutral] of paintNeutral) {
    if (ignoreMotion && (property === "animation-name" || property === "transition-property")) continue
    const read = values.read(property, paintShorthands.get(property) ?? [], readTokenValue, root)
    if (read.kind === "unknown") return read.reason
    if (read.kind === "value" && read.value !== neutral && !(property === "opacity" && (read.value === "100%" || Number(read.value) >= 1)))
      return `paint effect '${property}: ${read.value}' can alter the foreground or backdrop`
  }
  return undefined
}

export const effectiveColorInput = (raw: ColorInput, backdrop?: ColorInput, opacity?: number): CssValue<ColorInput> => {
  const parsed = parseColor(raw)
  if (!parsed.ok) return unknown(parsed.reason)
  const foreground = opacity === undefined ? parsed.value : { ...parsed.value, a: pointInterval(opacity) }
  if (foreground.a.lo >= 1) return valueOf(raw)
  if (backdrop === undefined) return unknown("the translucent background has no demonstrated opaque backdrop")
  const behind = parseColor(backdrop)
  if (!behind.ok || behind.value.a.lo < 1) return unknown("the backdrop is not a demonstrated opaque color")
  if (foreground.a.hi === 0) return valueOf(backdrop)
  return valueOf({ ...compositeOverInterval(foreground, behind.value), a: pointInterval(1) })
}

export const colorPropertyValue = (read: CssValue<string>, current: string | undefined): string | undefined => {
  if (read.kind !== "value" || read.value === "inherit" || read.value === "initial") return undefined
  if (!usesCurrentColor(read.value)) return read.value
  return current === undefined || read.value === "currentcolor" ? current : withCurrentColor(read.value, current)
}
