import { singleColor } from "./color"
import { cssWide, invalid, unknown, unset, valueOf, type CssValue, type Reading } from "./cascade"
import { addLengths, boundLength, cssLength, px, type CssLength, type LengthReferences } from "./lengths"
import { cssWords, isIdent, type CssToken, type Declaration } from "./syntax"
import { cssValueText, type StyleValues } from "./values"

export type Side = "top" | "right" | "bottom" | "left"
const sideIndex: Readonly<Record<Side, number>> = { top: 0, right: 1, bottom: 2, left: 3 }
type Axis = "vw" | "vh"
type Length = CssLength | "auto"

export interface BoxEdgeContext {
  readonly direction: "ltr" | "rtl"
  readonly lengths?: LengthReferences
  readonly borderKeywords?: Readonly<Record<"thin" | "medium" | "thick", number>>
  readonly defaultBorderWidth?: number
}

const logical = (side: Side, direction: BoxEdgeContext["direction"] = "ltr"): string =>
  side === "top" ? "block-start" : side === "bottom" ? "block-end" : (side === "left") === (direction === "ltr") ? "inline-start" : "inline-end"

const edgeDeclarations = (group: string, side: Side, direction: BoxEdgeContext["direction"] | undefined): readonly string[] => {
  const axis = side === "top" || side === "bottom" ? "block" : "inline"
  return [group, `${group}-${axis}`, `${group}-${logical(side, direction)}`]
}

const selectEdge = (
  tokens: readonly CssToken[],
  declaration: Declaration,
  group: string,
  side: Side,
  direction: BoxEdgeContext["direction"] | undefined
): readonly CssToken[] | undefined => {
  const property = declaration.property
  if (cssWide(tokens) !== undefined) return tokens
  if (property === group) {
    const parts = cssWords(tokens)
    if (parts.length < 1 || parts.length > 4) return undefined
    if (sideIndex[side] === 0) return parts[0]
    if (sideIndex[side] === 1) return parts[1] ?? parts[0]
    if (sideIndex[side] === 2) return parts[2] ?? parts[0]
    return parts[3] ?? parts[1] ?? parts[0]
  }
  if (property === `${group}-block` || property === `${group}-inline`) {
    const parts = cssWords(tokens)
    return parts.length === 1 || parts.length === 2 ? (logical(side, direction).endsWith("start") ? parts[0] : (parts[1] ?? parts[0])) : undefined
  }
  return tokens
}

export const boxEdge = (
  values: StyleValues,
  group: "inset" | "margin" | "padding" | "scroll-padding" | "scroll-margin",
  side: Side,
  axis: Axis,
  root = false,
  context?: BoxEdgeContext
): CssValue<Length> => {
  const property = group === "inset" ? side : `${group}-${side}`
  return values.read(
    property,
    edgeDeclarations(group, side, context?.direction),
    (tokens, declaration) => {
      const selected = selectEdge(tokens, declaration, group, side, context?.direction)
      const nonnegative = group === "padding" || group === "scroll-padding"
      const read = (part: readonly CssToken[]): Reading<Length> => {
        const val = cssLength(part, axis, group !== "scroll-margin", nonnegative, context?.lengths)
        return context !== undefined && group === "padding" && val.kind === "value" && val.value === "auto" ? invalid : val
      }
      if (context !== undefined && cssWide(tokens) === undefined && [group, `${group}-block`, `${group}-inline`].includes(declaration.property)) {
        for (const part of cssWords(tokens)) {
          const value = read(part)
          if (value.kind === "invalid" || value.kind === "unknown") return value
        }
      }
      return selected === undefined ? invalid : read(selected)
    },
    root
  )
}

const wordValue = (tokens: readonly CssToken[], allowed: readonly string[]): Reading<string> => {
  const reset = cssWide(tokens)
  if (reset === "initial" || reset === "unset") return unset
  if (reset !== undefined) return unknown(`value '${reset}' depends on the parent or CSS origin`)
  const raw = tokens.length === 1 && tokens[0]?.kind === "ident" ? tokens[0].value.toLowerCase() : undefined
  return raw !== undefined && allowed.includes(raw) ? valueOf(raw) : invalid
}

export const cssKeyword = (values: StyleValues, property: string, allowed: readonly string[], root = false): CssValue<string> =>
  values.read(property, [], (tokens) => wordValue(tokens, allowed), root)

const borderStyles = ["none", "hidden", "solid", "dashed", "dotted", "double", "groove", "ridge", "inset", "outset"] as const

const borderComponent = (tokens: readonly CssToken[], declaration: Declaration, side: Side, what: "style" | "width", context?: BoxEdgeContext): Reading<string | Length> => {
  const length = (part: readonly CssToken[]): Reading<Length> => {
    if (part.length === 1) {
      for (const keyword of ["thin", "medium", "thick"] as const) {
        const value = context?.borderKeywords?.[keyword]
        if (value !== undefined && isIdent(part[0], keyword)) return valueOf(px(value))
      }
    }
    return cssLength(part, "vw", false, true, context?.lengths)
  }
  if (cssWide(tokens) !== undefined) return what === "style" ? wordValue(tokens, borderStyles) : length(tokens)
  if (declaration.property === `border-${what}`) {
    const selected = selectEdge(tokens, { ...declaration, property: "border" }, "border", side, context?.direction)
    if (selected === undefined) return invalid
    if (context !== undefined) {
      for (const part of cssWords(tokens)) {
        const read = what === "style" ? wordValue(part, borderStyles) : length(part)
        if (read.kind === "invalid" || read.kind === "unknown") return read
      }
    }
    return what === "style" ? wordValue(selected, borderStyles) : length(selected)
  }
  if (declaration.property.endsWith(`-${what}`)) return what === "style" ? wordValue(tokens, borderStyles) : length(tokens)

  const cluster = cssWords(tokens)
  let style: string | undefined
  let width: readonly CssToken[] | undefined
  let painted = false
  for (const part of cluster) {
    if (part.length === 1 && borderStyles.some((candidate) => isIdent(part[0], candidate))) {
      if (style !== undefined) return invalid
      style = part[0]!.value.toLowerCase()
    } else if (part[0]?.kind === "number" || (part[0]?.kind === "ident" && ["thin", "medium", "thick", "calc", "min", "max", "clamp"].includes(part[0].value.toLowerCase()))) {
      if (width !== undefined) return invalid
      width = part
    } else {
      const color = singleColor(part)
      if (painted || color.kind === "invalid") return invalid
      if (color.kind !== "value") return unknown("border color needs value validation before the shorthand can be used")
      painted = true
    }
  }
  if (context !== undefined && width !== undefined) {
    const value = length(width)
    if (value.kind === "invalid" || value.kind === "unknown") return value
  }
  if (what === "style") return valueOf(style ?? "none")
  return width === undefined
    ? context?.borderKeywords === undefined
      ? unknown("border uses the user-agent medium width")
      : valueOf(px(context.borderKeywords.medium))
    : length(width)
}

export const borderWidth = (values: StyleValues, side: Side, context?: BoxEdgeContext): CssValue<CssLength> => {
  const logicalSide = logical(side, context?.direction)
  const aliases = ["border", `border-${side}`, `border-${logicalSide}`, side === "top" || side === "bottom" ? "border-block" : "border-inline"]
  const style = values.read(`border-${side}-style`, [...aliases, "border-style", `border-${logicalSide}-style`], (tokens, decl) =>
    borderComponent(tokens, decl, side, "style", context)
  )
  if (style.kind === "unknown") return style
  if (style.kind === "value" ? style.value === "none" || style.value === "hidden" : style.kind !== "missing" || context?.defaultBorderWidth === undefined) return valueOf(px(0))
  const width = values.read(`border-${side}-width`, [...aliases, "border-width", `border-${logicalSide}-width`], (tokens, decl) =>
    borderComponent(tokens, decl, side, "width", context)
  )
  if (width.kind === "value" && typeof width.value !== "string") return valueOf(width.value)
  if (width.kind === "missing" && context?.defaultBorderWidth !== undefined) return valueOf(px(context.defaultBorderWidth))
  return width.kind === "unknown" ? width : context?.borderKeywords === undefined ? unknown("visible border has an unresolved width") : valueOf(px(context.borderKeywords.medium))
}

export const defaultLength = (value: CssValue<Length>, fallback: CssLength): CssValue<CssLength> =>
  value.kind === "unknown" ? value : value.kind === "value" && value.value !== "auto" ? valueOf(value.value) : valueOf(fallback)

const prunedSum = (pieces: readonly CssLength[]): CssLength | undefined =>
  pieces.reduce<CssLength | undefined>((acc, next) => (acc === undefined ? undefined : addLengths(acc, next)), px(0))

export const boxSize = (values: StyleValues, axis: Axis): CssValue<CssLength> => {
  const vertical = axis === "vh"
  const name = vertical ? "height" : "width"
  const logicalName = vertical ? "block-size" : "inline-size"
  const sideStart = vertical ? "top" : "left"
  const sideEnd = vertical ? "bottom" : "right"
  const declared = values.read(name, [logicalName], (tokens) => cssLength(tokens, axis, true, true))
  if (declared.kind === "unknown") return declared
  if (declared.kind !== "value" || declared.value === "auto") return unknown(`automatic ${name} needs content and available-space geometry`)
  const min = values.read(`min-${name}`, [`min-${logicalName}`], (tokens) => cssLength(tokens, axis, true, true))
  if (min.kind === "unknown") return min
  const max = values.read(`max-${name}`, [`max-${logicalName}`], (tokens) => (tokens.length === 1 && isIdent(tokens[0], "none") ? unset : cssLength(tokens, axis, true, true)))
  if (max.kind === "unknown") return max
  const capped = max.kind === "value" && max.value !== "auto" ? boundLength(declared.value, max.value, "min") : declared.value
  if (capped === undefined) return unknown("box maximum size exceeds the piecewise geometry budget")
  const size = boundLength(capped, min.kind === "value" && min.value !== "auto" ? min.value : px(0), "max")
  if (size === undefined) return unknown("box minimum size exceeds the piecewise geometry budget")

  const firstPadding = defaultLength(boxEdge(values, "padding", sideStart, "vw"), px(0))
  const lastPadding = defaultLength(boxEdge(values, "padding", sideEnd, "vw"), px(0))
  const firstBorder = borderWidth(values, sideStart)
  const lastBorder = borderWidth(values, sideEnd)
  const parts: CssLength[] = []
  for (const part of [firstPadding, lastPadding, firstBorder, lastBorder]) {
    if (part.kind !== "value") return part.kind === "unknown" ? part : unknown("box has unresolved padding or borders")
    parts.push(part.value)
  }
  const edges = prunedSum(parts)
  if (edges === undefined) return unknown("the sum of box padding and borders exceeds the geometry budget")
  const sizing = cssKeyword(values, "box-sizing", ["content-box", "border-box"])
  if (sizing.kind === "unknown") return sizing
  const outer = sizing.kind === "value" && sizing.value === "border-box" ? boundLength(size, edges, "max") : addLengths(size, edges)
  return outer === undefined ? unknown("the border box exceeds the piecewise geometry budget") : valueOf(outer)
}

export const ownLayoutIssue = (values: StyleValues): string | undefined => {
  for (const [property, normal] of [
    ["transform", "none"],
    ["translate", "none"],
    ["scale", "none"],
    ["rotate", "none"],
    ["perspective", "none"],
    ["zoom", "1"],
    ["writing-mode", "horizontal-tb"],
    ["direction", "ltr"],
    ["animation-name", "none"],
    ["transition-property", "none"],
  ] as const) {
    const found = values.read(property, property === "animation-name" ? ["animation"] : property === "transition-property" ? ["transition"] : [], (tokens) => {
      const wide = cssWide(tokens)
      return wide === "initial" ? unset : wide === undefined ? valueOf(cssValueText(tokens).toLowerCase()) : unknown(`layout uses '${wide}'`)
    })
    if (found.kind === "unknown") return found.reason
    if (found.kind === "value" && found.value !== normal) return `'${property}: ${found.value}' can change the modeled box or axis`
  }
  return undefined
}
