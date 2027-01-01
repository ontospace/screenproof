import { typedValue } from "../../../lang/css/declaration"
import { authoredNumbers, decimalOr } from "../../../lang/css/math"
import { lConst } from "../../../check/layout/constraints"
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "../cascade"
import type { DocumentElement } from "../document"
import type { Side } from "../focus-box"
import { cssExactNumber } from "../scalar"
import { cssText, cssWords, type CssToken } from "../syntax"
import { LayoutUnsupported, minus, plus, scale, sum, type Dimension, zero } from "./geometry"
import type { ElementStyles, Overflow } from "./styles"

export interface Rect {
  readonly x: Dimension
  readonly y: Dimension
  readonly width: Dimension
  readonly height: Dimension
}

export type Edges<T = Dimension> = Readonly<Record<Side, T>>
export type Position = "static" | "relative" | "absolute" | "fixed" | "sticky"
export type LayoutDisplay = "block" | "inline" | "none" | "contents" | "flow-root" | "flex" | "grid" | "inline-block" | "inline-flex" | "inline-grid"

export interface NaturalMedia {
  readonly width: Dimension
  readonly height: Dimension
  readonly ratio?: { readonly width: number; readonly height: number }
  readonly unknownRatio?: true
}

export interface BoxInput {
  readonly width: Dimension
  readonly height?: Dimension
}

export interface BoxStyle {
  readonly node: DocumentElement
  readonly direction: "ltr" | "rtl"
  readonly position: Position
  readonly display: LayoutDisplay
  readonly overflowX: Overflow
  readonly overflowY: Overflow
  readonly clipMargin: Dimension
  readonly ellipsis: boolean
  readonly clamp?: number
  readonly padding: Edges
  readonly margin: Edges<Dimension | undefined>
  readonly border: Edges
  readonly declaredWidth?: Dimension
  readonly declaredHeight?: Dimension
  readonly minWidth?: Dimension
  readonly maxWidth?: Dimension
  readonly minHeight?: Dimension
  readonly maxHeight?: Dimension
  readonly borderBox: boolean
  readonly ratio?: { readonly width: number; readonly height: number; readonly preferNatural: boolean }
  readonly createsFlowRoot: boolean
}

export const start = (direction: BoxStyle["direction"]): "left" | "right" => (direction === "ltr" ? "left" : "right")
export const end = (direction: BoxStyle["direction"]): "left" | "right" => (direction === "ltr" ? "right" : "left")
export const inlineEdges = (edges: Edges<Dimension | undefined>): Dimension => plus(edges.left ?? zero, edges.right ?? zero)
export const blockEdges = (edges: Edges<Dimension | undefined>): Dimension => plus(edges.top ?? zero, edges.bottom ?? zero)
export const mapEdges = <T>(fn: (side: Side) => T): Edges<T> => ({ top: fn("top"), right: fn("right"), bottom: fn("bottom"), left: fn("left") })

const neutral = (styles: ElementStyles, node: DocumentElement, property: string, accepted: readonly string[], aliases: readonly string[] = []): void => {
  const raw = styles.slot(node, property, aliases)
  if (raw === undefined) return
  const value = cssText(raw).toLowerCase()
  if (["initial", "unset", ...accepted].includes(value)) return
  throw new LayoutUnsupported(node, `CSS '${property}: ${value}' can change the modeled coordinates or clipping.`)
}

const overflowModes: readonly Overflow[] = ["visible", "hidden", "clip", "auto", "scroll"]
const readOverflow = (styles: ElementStyles, node: DocumentElement, axis: "x" | "y"): Overflow =>
  styles.get(
    node,
    styles.styles(node).read(`overflow-${axis}`, ["overflow"], (tokens, declaration): Reading<Overflow> => {
      const wide = cssWide(tokens)
      if (wide === "initial" || wide === "unset") return unset
      if (wide !== undefined) return unknown(`Overflow '${wide}' needs the surrounding cascade.`)
      const words = cssWords(tokens)
      const expanded = declaration.property === "overflow" && words.length === 1 ? [words[0]!, words[0]!] : words
      if (expanded.length !== (declaration.property === "overflow" ? 2 : 1)) return invalid
      const decoded = expanded.map((word) => (word.length === 1 && word[0]?.kind === "ident" ? word[0].value.toLowerCase() : ""))
      if (decoded.some((word) => word !== "overlay" && !overflowModes.includes(word as Overflow))) return invalid
      const value = decoded[declaration.property === "overflow" && axis === "y" ? 1 : 0]!
      return valueOf(value === "overlay" ? "auto" : (value as Overflow))
    }),
    "visible"
  )

const computedOverflow = (own: Overflow, cross: Overflow): Overflow => {
  if (cross === "visible" || cross === "clip") return own
  if (own === "visible") return "auto"
  return own === "clip" ? "hidden" : own
}

const lineClamp = (styles: ElementStyles, node: DocumentElement, display: string): { readonly display: LayoutDisplay; readonly count?: number } => {
  const standard = styles.slot(node, "line-clamp", ["max-lines"])
  const webkit = styles.slot(node, "-webkit-line-clamp")
  const legacyDisplay = display === "-webkit-box" || display === "-webkit-inline-box"
  const legacy = legacyDisplay && styles.word(node, "-webkit-box-orient", "horizontal", ["vertical", "horizontal"]) === "vertical"
  const read = (tokens: readonly CssToken[] | undefined): number | undefined => {
    if (tokens === undefined || ["none", "initial", "unset"].includes(cssText(tokens))) return undefined
    if (tokens.length === 1 && tokens[0]?.kind === "number") {
      const count = cssExactNumber(tokens[0].value, 0, 1000)
      if (count !== undefined && Number.isInteger(count) && count >= 1) return count
    }
    throw new LayoutUnsupported(node, "The line clamp requires an integer line count or further standard line-clamp parsing.")
  }
  const limit = standard === undefined ? (legacy ? read(webkit) : undefined) : read(standard)
  if (legacyDisplay && limit === undefined) throw new LayoutUnsupported(node, "The legacy box display needs its descendant box formatting algorithm.")
  const effective = display === "-webkit-box" ? "flow-root" : display === "-webkit-inline-box" ? "inline-block" : (display as LayoutDisplay)
  return limit === undefined ? { display: effective } : { display: effective, count: limit }
}

const fallbackMargin = (styles: ElementStyles, node: DocumentElement, side: Side): Dimension => {
  const vertical = side === "top" || side === "bottom"
  if (node.tag === "body") return lConst(8)
  if (node.tag === "blockquote" || node.tag === "figure") return vertical ? styles.text(node).fontSize : lConst(40)
  if (!vertical) return zero
  const coefficient: Readonly<Record<string, number>> = { p: 1, pre: 1, h1: 0.67, h2: 0.83, h3: 1, h4: 1.33, h5: 1.67, h6: 2.33 }
  return scale(coefficient[node.tag] ?? 0, styles.text(node).fontSize)
}

export const sizeAttribute = (node: DocumentElement, name: "width" | "height"): number | undefined => {
  const raw = node.attributes.get(name)?.trim()
  if (raw === undefined || raw.length === 0 || [...raw].some((char) => char < "0" || char > "9")) return undefined
  return cssExactNumber(raw, 0, 1e9)
}

const aspectRatio = (styles: ElementStyles, node: DocumentElement): BoxStyle["ratio"] => {
  const tokens = styles.slot(node, "aspect-ratio")
  if (tokens === undefined) {
    const width = sizeAttribute(node, "width")
    const height = sizeAttribute(node, "height")
    return width !== undefined && width > 0 && height !== undefined && height > 0 ? { width, height, preferNatural: true } : undefined
  }
  const text = cssText(tokens)
  if (["initial", "unset"].includes(text)) return undefined
  const typed = typedValue("aspect-ratio", text)
  if (typed !== undefined && !typed.ratio) return undefined
  const numbers = authoredNumbers(tokens)
  const [width, height] = (typed?.ratio ?? []).map((part, index) => {
    const lexeme = index === 0 ? numbers.decimal(part, "") : decimalOr(numbers, part, 1)
    return lexeme === undefined ? undefined : cssExactNumber(lexeme, 0, 1e9)
  })
  if (width === undefined || height === undefined || width <= 0 || height <= 0)
    throw new LayoutUnsupported(node, "The preferred aspect ratio is outside the supported positive range.")
  return { width, height, preferNatural: typed!.auto }
}

const controlProfile = (
  node: DocumentElement
): { readonly borderBox: boolean; readonly inlinePadding: number; readonly blockPadding: number; readonly border: number } | undefined => {
  const type = node.attributes.get("type")?.toLowerCase() ?? "text"
  if (node.tag === "button" || (node.tag === "input" && ["button", "submit", "reset"].includes(type))) return { borderBox: true, inlinePadding: 6, blockPadding: 1, border: 2 }
  if (node.tag === "textarea") return { borderBox: false, inlinePadding: 2, blockPadding: 2, border: 1 }
  if (node.tag !== "input" && node.tag !== "select") return undefined
  if (node.tag === "input" && ["text", "search", "email", "password", "url", "tel", "number"].includes(type))
    return { borderBox: type === "search", inlinePadding: 2, blockPadding: 1, border: 2 }
  throw new LayoutUnsupported(node, `The user-agent layout profile does not specify native ${node.tag} '${type}' box metrics.`)
}

export const styledBox = (styles: ElementStyles, node: DocumentElement, containing: BoxInput, displayInput: string): BoxStyle => {
  const { width, height } = containing
  const direction = styles.text(node).direction
  const clipped = lineClamp(styles, node, displayInput)
  const position = styles.word(node, "position", "static", ["static", "relative", "absolute", "fixed", "sticky"] as const)
  for (const property of ["transform", "scale", "translate", "rotate", "perspective", "clip-path", "mask", "mask-image", "filter", "backdrop-filter", "contain"])
    neutral(styles, node, property, ["none"])
  neutral(styles, node, "animation-name", ["none"], ["animation"])
  neutral(styles, node, "transition-property", ["none"], ["transition"])
  neutral(styles, node, "writing-mode", ["horizontal-tb"])
  neutral(styles, node, "zoom", ["1", "normal"])
  neutral(styles, node, "container-type", ["normal"])
  neutral(styles, node, "content-visibility", ["visible"])
  neutral(styles, node, "scrollbar-gutter", ["auto"])
  neutral(styles, node, "will-change", ["auto"])
  neutral(styles, node, "float", ["none"])
  neutral(styles, node, "clear", ["none"])
  neutral(styles, node, "clip", ["auto"])
  neutral(styles, node, "box-decoration-break", ["slice"])
  neutral(styles, node, "shape-outside", ["none"])
  for (const property of ["column-count", "column-width"]) neutral(styles, node, property, ["auto"], ["columns"])
  const rawX = readOverflow(styles, node, "x")
  const rawY = readOverflow(styles, node, "y")
  const overflowX = computedOverflow(rawX, rawY)
  const overflowY = computedOverflow(rawY, rawX)
  if (overflowX !== "visible" || overflowY !== "visible") {
    for (const name of ["top-left", "top-right", "bottom-left", "bottom-right", "start-start", "start-end", "end-start", "end-end"])
      neutral(styles, node, `border-${name}-radius`, ["0", "0px", "0%"], ["border-radius"])
  }
  const ellipsis = styles.word(node, "text-overflow", "clip", ["clip", "ellipsis"]) === "ellipsis"
  const nativeControl = controlProfile(node)
  const replaced = node.tag === "img" || node.tag === "canvas" || node.tag === "video"
  const hintWidth = replaced ? sizeAttribute(node, "width") : undefined
  const hintHeight = replaced ? sizeAttribute(node, "height") : undefined
  const declaredWidth = styles.dimension(node, "width", ["inline-size"], width, hintWidth === undefined ? undefined : lConst(hintWidth))
  const declaredHeight = styles.dimension(node, "height", ["block-size"], height, hintHeight === undefined ? undefined : lConst(hintHeight))
  const minWidth = styles.dimension(node, "min-width", ["min-inline-size"], width)
  const maxWidth = styles.dimension(node, "max-width", ["max-inline-size"], width)
  const minHeight = styles.dimension(node, "min-height", ["min-block-size"], height)
  const maxHeight = styles.dimension(node, "max-height", ["max-block-size"], height)
  const sizing =
    styles.slot(node, "box-sizing") === undefined
      ? nativeControl?.borderBox === true
        ? "border-box"
        : "content-box"
      : styles.word(node, "box-sizing", "content-box", ["border-box", "content-box"])
  const borderBox = sizing === "border-box"
  styles.word(node, "appearance", "auto", ["auto", "none"], undefined, ["-webkit-appearance"])
  const root =
    node.parent === undefined ||
    position === "absolute" ||
    position === "fixed" ||
    clipped.display !== "block" ||
    (overflowX !== "visible" && overflowX !== "clip") ||
    (overflowY !== "visible" && overflowY !== "clip")
  const ratio = aspectRatio(styles, node)
  return {
    node,
    direction,
    position,
    display: clipped.display,
    overflowX,
    overflowY,
    ellipsis,
    clipMargin: overflowX === "clip" || overflowY === "clip" ? (styles.dimension(node, "overflow-clip-margin", [], undefined) ?? zero) : zero,
    ...(clipped.count === undefined ? {} : { clamp: clipped.count }),
    borderBox,
    createsFlowRoot: root,
    padding: mapEdges(
      (side) =>
        styles.edge(
          node,
          "padding",
          side,
          width,
          nativeControl === undefined ? zero : lConst(side === "left" || side === "right" ? nativeControl.inlinePadding : nativeControl.blockPadding)
        ) ?? zero
    ),
    margin: mapEdges((side) => styles.edge(node, "margin", side, width, fallbackMargin(styles, node, side))),
    border: mapEdges((side) => styles.border(node, side, nativeControl?.border)),
    ...(declaredWidth === undefined ? {} : { declaredWidth }),
    ...(declaredHeight === undefined ? {} : { declaredHeight }),
    ...(minWidth === undefined ? {} : { minWidth }),
    ...(maxWidth === undefined ? {} : { maxWidth }),
    ...(minHeight === undefined ? {} : { minHeight }),
    ...(maxHeight === undefined ? {} : { maxHeight }),
    ...(ratio === undefined ? {} : { ratio }),
  }
}

export const decorationWidth = (style: BoxStyle): Dimension => plus(inlineEdges(style.border), inlineEdges(style.padding))
export const decorationHeight = (style: BoxStyle): Dimension => plus(blockEdges(style.border), blockEdges(style.padding))

export const contentSize = (styles: ElementStyles, box: BoxStyle, specified: Dimension, axis: "width" | "height"): Dimension => {
  if (!box.borderBox) return specified
  const edges = axis === "width" ? decorationWidth(box) : decorationHeight(box)
  return styles.g.max(zero, minus(specified, edges))
}

export const constrainedSize = (styles: ElementStyles, box: BoxStyle, content: Dimension, axis: "width" | "height"): Dimension => {
  const min = axis === "width" ? box.minWidth : box.minHeight
  const max = axis === "width" ? box.maxWidth : box.maxHeight
  const capped = max === undefined ? content : styles.g.min(content, contentSize(styles, box, max, axis))
  return min === undefined ? capped : styles.g.max(capped, contentSize(styles, box, min, axis))
}

export const calcRatio = (
  styles: ElementStyles,
  node: DocumentElement,
  side: "width" | "height",
  input: Dimension,
  ratio: { readonly width: number; readonly height: number }
): Dimension => {
  const [num, den] = side === "width" ? [ratio.width, ratio.height] : [ratio.height, ratio.width]
  if (num === den) return input
  return styles.g.fraction(input, num, den, `aspect_${node.order}_${side}`)
}

export const xInset = (box: BoxStyle): Dimension => sum([box.border.left, box.padding.left])
export const yInset = (box: BoxStyle): Dimension => sum([box.border.top, box.padding.top])
