import { compositeOverInterval, parseColor, type ColorInput } from "../../check/color/contrast"
import { pointInterval } from "../../check/layout/interval"
import { cssWide, invalid, unknown, unset, valueOf, type CssValue, type Reading } from "./cascade"
import { cssWords, isIdent, isSymbol, splitCss, type CssToken, type Declaration } from "./syntax"
import { cssValueText, sameWord, type StyleValues } from "./values"

const colorFunction = /^(?:rgba?|hsla?|hwb|lab|lch|oklab|oklch|color|color-mix|light-dark|device-cmyk|contrast-color)\(/
const imageFunction = /^(?:url|(?:repeating-)?(?:linear|radial|conic)-gradient|image|image-set|cross-fade|element|paint)\(/
const namedSystemColor = new Set([
  "accentcolor",
  "accentcolortext",
  "activetext",
  "buttonborder",
  "buttonface",
  "buttontext",
  "canvas",
  "canvastext",
  "field",
  "fieldtext",
  "graytext",
  "highlight",
  "highlighttext",
  "linktext",
  "mark",
  "marktext",
  "selecteditem",
  "selecteditemtext",
  "visitedtext",
])

export const singleColor = (tokens: readonly CssToken[]): Reading<string> => {
  const keyword = cssWide(tokens)
  if (keyword === "inherit") return valueOf("inherit")
  if (keyword === "initial") return valueOf("initial")
  if (keyword === "unset") return unset
  if (keyword !== undefined) return unknown(`color uses ${keyword}`)
  const raw = tokens.length === 1 && tokens[0]?.kind === "ident" ? tokens[0].value : cssValueText(tokens)
  const normalized = raw.toLowerCase()
  if (normalized === "currentcolor") return valueOf("currentcolor")
  const parsed = parseColor(raw)
  if (parsed.ok) return valueOf(raw)
  if (parsed.malformed && (raw.startsWith("#") || /^rgba?\([^()]*\)$/i.test(raw) || /^color\(srgb [^()]*\)$/i.test(raw))) return invalid
  if (cssWords(tokens).length !== 1) return invalid
  if (normalized.includes("(") || namedSystemColor.has(normalized) || normalized.startsWith("-")) return unknown(`unsupported CSS paint '${raw}' (${parsed.reason})`)
  return invalid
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
  const layers = splitCss(tokens, (token) => isSymbol(token, ","))
  let color = "transparent"
  let colored = false
  let image = false
  let clipText = false
  for (let i = 0; i < layers.length; i += 1) {
    const layer = layers[i]!
    const pieces = cssWords(layer)
    if (pieces.length === 0) return invalid
    const components = new Set<string>()
    for (const piece of pieces) {
      const raw = cssValueText(piece).toLowerCase()
      const resolved = singleColor(piece)
      let component: string
      if (resolved.kind === "value") {
        if (colored || i !== layers.length - 1 || cssWide(piece) !== undefined) return invalid
        color = resolved.value
        colored = true
        component = "color"
      } else if (imageFunction.test(raw) || raw.startsWith("-webkit-image-set(") || raw === "none") {
        image ||= raw !== "none"
        component = "image"
      } else if (["repeat", "space", "round", "no-repeat", "repeat-x", "repeat-y"].includes(raw)) component = "repeat"
      else if (["scroll", "fixed", "local"].includes(raw)) component = "attachment"
      else if (["border-box", "padding-box", "content-box", "text"].includes(raw)) {
        clipText ||= raw === "text"
        component = "clip/origin"
      } else if (resolved.kind === "unknown" && colorFunction.test(raw)) return resolved
      else return unknown(`background shorthand component '${raw}' needs CSS value and position resolution`)
      if (components.has(component)) return unknown(`multiple background ${component} components need CSS shorthand validation`)
      components.add(component)
    }
  }
  return valueOf({ color, image, clipText })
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
  const layers = splitCss(tokens, (token) => isSymbol(token, ","))
  return layers.every((layer) => sameWord(layer, "none") || imageFunction.test(cssValueText(layer).toLowerCase()))
    ? valueOf(layers.some((layer) => !sameWord(layer, "none")))
    : unknown(`cannot resolve background image '${cssValueText(tokens)}'`)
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
  return valueOf(tokens.some((token) => isIdent(token, "text")))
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
  return read.value === "currentcolor" ? current : read.value
}
