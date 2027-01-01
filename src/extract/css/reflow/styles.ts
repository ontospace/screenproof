import { lConst, normalizeExactExpr } from "../../../check/layout/constraints"
import { cssWide, unknown, unset, valueOf, type CssValue, type Reading } from "../cascade"
import type { DocumentElement } from "../document"
import { boxEdge, borderWidth, type BoxEdgeContext, type Side } from "../focus-box"
import { cssLength, type CssLength, type LengthReferences } from "../lengths"
import { cssExactNumber } from "../scalar"
import { cssText, cssWords, isIdent, isSymbol, topLevelIndex, trimCss, type CssToken } from "../syntax"
import type { StyleValues } from "../values"
import { resolvedEmbeddedFont, type FontAdvances } from "./fonts"
import { whiteSpace } from "./whitespace"
import { LayoutUnsupported, scale, type Dimension, type Geometry, zero } from "./geometry"

type Direction = "ltr" | "rtl"
export type WhiteSpace = "normal" | "nowrap" | "pre" | "pre-line" | "pre-wrap" | "break-spaces"
export type Overflow = "visible" | "hidden" | "clip" | "auto" | "scroll"

const inlineTags = new Set([
  "a",
  "abbr",
  "b",
  "cite",
  "code",
  "em",
  "i",
  "kbd",
  "label",
  "mark",
  "s",
  "samp",
  "span",
  "strong",
  "time",
  "u",
  "var",
  "data",
  "output",
  "br",
  "wbr",
  "picture",
])
const noBoxes = new Set(["head", "link", "meta", "script", "style", "title", "template", "base", "source", "track"])
const nativeControls = new Set(["button", "input", "select", "textarea"])
const nonRegularTags = new Set(["b", "strong", "em", "i", "address", "h1", "h2", "h3", "h4", "h5", "h6"])
const defaultMonospace = new Set(["pre", "code", "kbd", "samp"])
const defaultBlocks = new Set([
  "html",
  "body",
  "address",
  "article",
  "aside",
  "div",
  "footer",
  "form",
  "header",
  "main",
  "nav",
  "section",
  "summary",
  "p",
  "pre",
  "blockquote",
  "h1",
  "h2",
  "h3",
  "h4",
  "h5",
  "h6",
  "hr",
  "figure",
  "figcaption",
])
const atomicTags = new Set(["button", "input", "select", "textarea", "img", "canvas", "video", "audio", "meter", "progress"])
const unsupportedBlocks = new Set([
  "table",
  "caption",
  "col",
  "colgroup",
  "thead",
  "tbody",
  "tfoot",
  "tr",
  "td",
  "th",
  "ol",
  "ul",
  "li",
  "dl",
  "dt",
  "dd",
  "fieldset",
  "legend",
  "details",
])
const displayAliases: Readonly<Record<string, string>> = {
  "block flow": "block",
  "block flow-root": "flow-root",
  "inline flow": "inline",
  "inline flow-root": "inline-block",
  "block flex": "flex",
  "inline flex": "inline-flex",
  "block grid": "grid",
  "inline grid": "inline-grid",
}

const inherits = (tokens: readonly CssToken[], inherited: boolean): Reading<"inherit" | "reset"> | undefined => {
  const wide = cssWide(tokens)
  if (wide === undefined) return undefined
  if (wide === "inherit" || (wide === "unset" && inherited)) return valueOf("inherit")
  if (wide === "initial" || wide === "unset") return valueOf("reset")
  return unknown(`the CSS-wide keyword '${wide}' needs additional origin or layer evidence`)
}

const cssWideTokens = (tokens: readonly CssToken[]): Reading<readonly CssToken[]> =>
  cssWide(tokens) === "revert" || cssWide(tokens) === "revert-layer" ? unknown("CSS revert needs the underlying origin or layer.") : valueOf(tokens)

const shorthandSlots = (
  tokens: readonly CssToken[]
): { readonly size: readonly CssToken[]; readonly height?: readonly CssToken[]; readonly families: string; readonly regular: boolean } | undefined => {
  const parts = cssWords(tokens)
  let start = 0
  while (start < parts.length) {
    const part = parts[start]!
    const first = part[0]
    const optional =
      (part.length === 1 &&
        first?.kind === "ident" &&
        ["normal", "italic", "oblique", "small-caps", "bold", "bolder", "lighter", "condensed", "expanded"].includes(first.value.toLowerCase())) ||
      (part.length === 1 && first?.kind === "number" && Number(first.value) >= 1 && Number(first.value) <= 1000)
    if (!optional) break
    start += 1
  }
  const body = trimCss(tokens.slice(tokens.indexOf(parts[start]?.[0] ?? tokens[0]!) + (start === parts.length ? tokens.length : 0)))
  const sizePart = cssWords(body)[0]
  if (sizePart === undefined) return undefined
  const slash = topLevelIndex(sizePart, 0, (token) => isSymbol(token, "/"))
  const size = slash < 0 ? sizePart : sizePart.slice(0, slash)
  let rest = trimCss(body.slice(sizePart.length))
  let height: readonly CssToken[] | undefined = slash < 0 ? undefined : sizePart.slice(slash + 1)
  if (height === undefined && isSymbol(rest[0], "/")) {
    rest = trimCss(rest.slice(1))
    height = []
  }
  if (height?.length === 0) {
    height = cssWords(rest)[0]
    if (height === undefined) return undefined
    rest = trimCss(rest.slice(height.length))
  }
  if (size.length === 0 || rest.length === 0) return undefined
  return {
    size,
    regular: parts.slice(0, start).every((part) => ["normal", "400"].includes(cssText(part))),
    families: cssText(rest).toLowerCase(),
    ...(height === undefined ? {} : { height }),
  }
}

const inheritedLine = (parent: TextStyle | undefined): Measure | undefined => parent?.computedLineHeight

type Measure = { readonly kind: "length"; readonly value: Dimension } | { readonly kind: "ratio"; readonly value: number }

export interface TextStyle {
  readonly direction: Direction
  readonly visibility: boolean
  readonly fontSize: Dimension
  readonly hasFontSize: boolean
  readonly rootSize: Dimension
  readonly families: string
  readonly fontKey: string
  readonly zeroAdvance: Dimension
  readonly monospace: boolean
  readonly authoredFont?: FontAdvances
  readonly regularFont: boolean
  readonly fontContext: string
  readonly computedLineHeight?: Measure
  readonly lineHeight: Dimension
  readonly letterSpacing: Dimension
  readonly wordSpacing: Dimension
  readonly align: "start" | "end" | "left" | "right" | "center"
  readonly whiteSpace: WhiteSpace
  readonly breakWords: "normal" | "anywhere" | "break-word"
  readonly wordBreak: "normal" | "keep-all" | "break-all" | "break-word"
  readonly hyphens: "manual" | "none" | "auto"
  readonly transform: "none" | "uppercase" | "lowercase"
  readonly indent?: { readonly tokens: readonly CssToken[]; readonly owner: DocumentElement }
}

const styleOwn = (node: DocumentElement, style: StyleValues, property: string, aliases: readonly string[] = []): CssValue<readonly CssToken[]> => {
  const selected = style.read(property, aliases, cssWideTokens)
  if (selected.kind === "unknown") throw new LayoutUnsupported(node, selected.reason)
  return selected
}

const rawWord = (tokens: readonly CssToken[]): string => cssText(tokens).toLowerCase()

export class ElementStyles {
  readonly #text = new Map<DocumentElement, TextStyle>()
  readonly #orderForFont = new Map<string, number>()
  readonly #referenceForFont = new Map<string, Dimension>()
  constructor(
    readonly g: Geometry,
    readonly styles: (node: DocumentElement) => StyleValues,
    readonly fonts: ReadonlyMap<string, FontAdvances> = new Map()
  ) {}

  get<T>(node: DocumentElement, value: CssValue<T>, fallback: T): T {
    if (value.kind === "unknown") throw new LayoutUnsupported(node, value.reason)
    return value.kind === "value" ? value.value : fallback
  }

  slot(node: DocumentElement, property: string, aliases: readonly string[] = []): readonly CssToken[] | undefined {
    return this.get(node, styleOwn(node, this.styles(node), property, aliases), undefined)
  }

  word<T extends string>(node: DocumentElement, property: string, fallback: T, allowed: readonly T[], inherited?: T, aliases: readonly string[] = []): T {
    const tokens = this.slot(node, property, aliases)
    if (tokens === undefined) return inherited ?? fallback
    const wide = inherits(tokens, inherited !== undefined)
    if (wide?.kind === "value") {
      if (wide.value === "inherit" && inherited === undefined) throw new LayoutUnsupported(node, `CSS '${property}: inherit' needs the parent's computed slot.`)
      return wide.value === "inherit" ? inherited! : fallback
    }
    const raw = rawWord(tokens)
    if (allowed.includes(raw as T)) return raw as T
    throw new LayoutUnsupported(node, `CSS '${property}: ${raw}' needs additional layout semantics.`)
  }

  display(node: DocumentElement): string {
    if (noBoxes.has(node.tag)) return "none"
    const hidden = node.attributes.get("hidden")
    if (hidden === "until-found") throw new LayoutUnsupported(node, "The until-found attribute changes box attachment after browser search.")
    const tokens = this.slot(node, "display")
    if (tokens === undefined) {
      if (hidden !== undefined || (node.tag === "input" && node.attributes.get("type")?.toLowerCase() === "hidden")) return "none"
      if (unsupportedBlocks.has(node.tag)) throw new LayoutUnsupported(node, `Default layout of <${node.tag}> is outside the block/inline flow model.`)
      if (inlineTags.has(node.tag)) return "inline"
      if (atomicTags.has(node.tag)) return "inline-block"
      if (defaultBlocks.has(node.tag)) return "block"
      throw new LayoutUnsupported(node, `Default layout of <${node.tag}> needs a user-agent box model.`)
    }
    const raw = rawWord(tokens)
    if (raw === "inherit") throw new LayoutUnsupported(node, "An inherited display type needs a parent computed box.")
    if (raw === "initial" || raw === "unset") return node.parent === undefined ? "block" : "inline"
    const display = displayAliases[raw] ?? raw
    if (!["block", "inline", "inline-block", "none", "contents", "flow-root", "flex", "inline-flex", "grid", "inline-grid", "-webkit-box", "-webkit-inline-box"].includes(display))
      throw new LayoutUnsupported(node, `CSS display '${display}' is outside the supported layout model.`)
    return display
  }

  direction(node: DocumentElement, parent: TextStyle | undefined): Direction {
    const attr = node.attributes.get("dir")?.toLowerCase()
    const tokens = this.slot(node, "direction")
    if (tokens === undefined && attr === "auto") throw new LayoutUnsupported(node, "dir=auto needs Unicode first-strong direction resolution.")
    const defaultDirection = attr === "rtl" || attr === "ltr" ? attr : (parent?.direction ?? "ltr")
    return tokens === undefined ? defaultDirection : this.word(node, "direction", "ltr", ["ltr", "rtl"], parent?.direction ?? "ltr")
  }

  private fontPart(node: DocumentElement, property: "font-size" | "line-height" | "font-family"): readonly CssToken[] | string | undefined {
    const selected = this.styles(node).read(property, ["font"], (tokens, declaration) => {
      if (declaration.property !== "font" || cssWide(tokens) !== undefined) return cssWideTokens(tokens)
      const parsed = shorthandSlots(tokens)
      if (parsed === undefined) return unknown(`The font shorthand '${cssText(tokens)}' needs additional font parsing.`)
      if (property === "font-size") return valueOf(parsed.size)
      if (property === "line-height") return parsed.height === undefined ? unset : valueOf(parsed.height)
      return valueOf(tokens)
    })
    const selectedValue = this.get(node, selected, undefined)
    if (property !== "font-family" || selectedValue === undefined) return selectedValue
    return selected.kind === "value" && selected.declaration?.property === "font" && cssWide(selectedValue) === undefined ? shorthandSlots(selectedValue)?.families : selectedValue
  }

  private readLength(node: DocumentElement, property: string, tokens: readonly CssToken[], refs: LengthReferences, nonnegative: boolean): Dimension {
    const measure = cssLength(tokens, "vw", refs.percent !== undefined, nonnegative, refs)
    if (measure.kind !== "value" || measure.value === "auto") {
      throw new LayoutUnsupported(node, measure.kind === "unknown" ? measure.reason : `Cannot lower ${property}: '${cssText(tokens)}'.`)
    }
    return this.g.resolve(measure.value)
  }

  private fontSize(node: DocumentElement, parent: TextStyle | undefined): Dimension {
    const tagScale: Readonly<Record<string, number>> = { h1: 2, h2: 1.5, h3: 1.17, h4: 1, h5: 0.83, h6: 0.67 }
    const base = parent?.fontSize ?? lConst(16)
    const part = this.fontPart(node, "font-size")
    if (part === undefined) return nativeControls.has(node.tag) ? lConst(13.3333) : scale(tagScale[node.tag] ?? 1, base)
    if (typeof part === "string") throw new LayoutUnsupported(node, "The font size is unresolved.")
    const type = inherits(part, true)
    if (type?.kind === "value") return type.value === "inherit" ? base : lConst(16)
    if (isIdent(part[0], "medium") && part.length === 1) return lConst(16)
    return this.readLength(node, "font-size", part, { percent: base, em: base, rem: parent?.rootSize ?? lConst(16), vw: this.g.vw, vh: this.g.vh }, true)
  }

  private lineHeight(node: DocumentElement, size: Dimension, rootSize: Dimension, parent: TextStyle | undefined): Measure | undefined {
    const part = this.fontPart(node, "line-height")
    if (part === undefined) return this.styles(node).read("line-height", ["font"], cssWideTokens).kind === "missing" ? inheritedLine(parent) : undefined
    if (typeof part === "string") throw new LayoutUnsupported(node, "The line height is unresolved.")
    const wide = inherits(part, true)
    if (wide?.kind === "value") return wide.value === "inherit" ? inheritedLine(parent) : undefined
    const first = part[0]
    if (part.length === 1 && isIdent(first, "normal")) return undefined
    if (part.length === 1 && first?.kind === "number") {
      const ratio = cssExactNumber(first.value, 0, 100)
      if (ratio !== undefined && ratio >= 0) return { kind: "ratio", value: ratio }
    }
    return { kind: "length", value: this.readLength(node, "line-height", part, { percent: size, em: size, rem: rootSize, vw: this.g.vw, vh: this.g.vh }, true) }
  }

  private fontFamily(node: DocumentElement, parent: TextStyle | undefined): string {
    const part = this.fontPart(node, "font-family")
    if (part === undefined) return nativeControls.has(node.tag) ? "sans-serif" : defaultMonospace.has(node.tag) ? "monospace" : (parent?.families ?? "serif")
    if (typeof part === "string") return part
    const wide = inherits(part, true)
    return wide?.kind === "value" ? (wide.value === "inherit" ? (parent?.families ?? "serif") : "serif") : rawWord(part)
  }

  metric(node: DocumentElement, fontKey: string, type: string, positive: boolean | "unbounded"): Dimension {
    const reference = `${fontKey}:${type}`
    const prior = this.#referenceForFont.get(reference)
    if (prior !== undefined) return prior
    const index = this.#orderForFont.get(reference) ?? this.#orderForFont.size
    this.#orderForFont.set(reference, index)
    const term = this.g.variable(`metric_${node.order}_${index}`, positive === "unbounded" ? positive : positive ? "positive" : "nonnegative")
    this.#referenceForFont.set(reference, term)
    return term
  }

  get metricReferences(): ReadonlyMap<string, Dimension> {
    return this.#referenceForFont
  }

  glyphAdvance(text: TextStyle, char: string): Dimension | undefined {
    const font = text.authoredFont
    if (font === undefined) return undefined
    const units = font.advances.get(char)
    if (units === undefined) return undefined
    const key = `${text.fontKey}:advance:${units}`
    const before = this.#referenceForFont.get(key)
    if (before !== undefined) return before
    const width = this.g.fraction(text.fontSize, units, font.unitsPerEm, "font_advance")
    this.#referenceForFont.set(key, width)
    return width
  }

  private spacing(node: DocumentElement, property: "word-spacing" | "letter-spacing", refs: LengthReferences, parent: Dimension): Dimension {
    const part = this.slot(node, property)
    if (part === undefined) return parent
    if (part.length === 1 && isIdent(part[0], "normal")) return zero
    const wide = inherits(part, true)
    if (wide?.kind === "value") return wide.value === "inherit" ? parent : zero
    return this.readLength(node, property, part, refs, false)
  }

  indent(node: DocumentElement, width: Dimension): Dimension {
    const source = this.text(node).indent
    return source === undefined ? zero : this.readLength(source.owner, "text-indent", source.tokens, this.refs(source.owner, width), false)
  }

  text(node: DocumentElement): TextStyle {
    const cached = this.#text.get(node)
    if (cached !== undefined) return cached
    const parent = node.parent === undefined ? undefined : this.text(node.parent)
    const direction = this.direction(node, parent)
    const visibility = this.word(node, "visibility", "visible", ["visible", "hidden", "collapse"], parent?.visibility === false ? "hidden" : "visible") === "visible"
    const fontSize = this.fontSize(node, parent)
    const hasFontSize = this.g.lessThan(zero, fontSize)
    const adjustedSize = this.slot(node, "font-size-adjust")
    if (adjustedSize !== undefined && !["none", "initial", "unset"].includes(cssText(adjustedSize)))
      throw new LayoutUnsupported(node, "Font aspect adjustment needs the selected font's x-height or cap height.")
    const rootSize = parent?.rootSize ?? fontSize
    const families = this.fontFamily(node, parent)
    const customAdvance = node.attributes.get("data-screenproof-text-cell")
    const measured = customAdvance === undefined ? undefined : cssExactNumber(customAdvance, 0, 1000)
    if (customAdvance !== undefined && (measured === undefined || measured <= 0))
      throw new LayoutUnsupported(node, "data-screenproof-text-cell must supply a positive decimal CSS-pixel glyph advance.")
    const normalized = normalizeExactExpr(fontSize)
    const fontSpec = this.slot(node, "font", [])
    const weight = this.slot(node, "font-weight", [])
    const face = this.slot(node, "font-style", [])
    const fontFlags = [
      weight,
      face,
      this.slot(node, "font-stretch"),
      this.slot(node, "font-variation-settings"),
      this.slot(node, "font-feature-settings"),
      this.slot(node, "font-variant"),
      this.slot(node, "font-variant-caps"),
      this.slot(node, "font-variant-numeric"),
    ]
    const regularFont =
      parent?.regularFont !== false &&
      !nonRegularTags.has(node.tag) &&
      fontFlags.every((tokens) => tokens === undefined || ["normal", "400", "initial", "inherit", "unset"].includes(cssText(tokens))) &&
      (fontSpec === undefined || cssWide(fontSpec) !== undefined || shorthandSlots(fontSpec)?.regular === true)
    const authored = measured === undefined && regularFont ? resolvedEmbeddedFont(this.fonts, families) : undefined
    const ownFlags = fontFlags.map((tokens) => (tokens === undefined ? undefined : cssText(tokens)))
    const fontContext = regularFont
      ? "normal"
      : JSON.stringify([parent?.fontContext, nonRegularTags.has(node.tag) ? node.tag : undefined, ownFlags, fontSpec?.map((token) => token.value)])
    const fontKey = JSON.stringify([families, normalized.constant.map(String), [...normalized.coeffs].map(([id, n]) => [id, n.map(String)]), fontContext])
    const zeroAdvance = !hasFontSize
      ? zero
      : measured !== undefined
        ? lConst(measured)
        : authored === undefined
          ? this.metric(node, fontKey, "zero", true)
          : this.g.fraction(fontSize, authored.advances.get("0")!, authored.unitsPerEm, "font_zero")
    const refs = { em: fontSize, rem: rootSize, ch: zeroAdvance, vw: this.g.vw, vh: this.g.vh }
    const computedLineHeight = this.lineHeight(node, fontSize, rootSize, parent)
    const indentTokens = this.slot(node, "text-indent")
    const indentWide = indentTokens === undefined ? undefined : inherits(indentTokens, true)
    const indent =
      indentTokens === undefined || (indentWide?.kind === "value" && indentWide.value === "inherit")
        ? parent?.indent
        : indentWide?.kind === "value"
          ? undefined
          : { tokens: indentTokens, owner: node }
    const lineHeight =
      computedLineHeight === undefined
        ? hasFontSize
          ? this.metric(node, fontKey, "normal-line", true)
          : zero
        : computedLineHeight.kind === "ratio"
          ? scale(computedLineHeight.value, fontSize)
          : computedLineHeight.value
    const boxText: TextStyle = {
      direction,
      visibility,
      fontSize,
      hasFontSize,
      rootSize,
      families,
      fontKey,
      zeroAdvance,
      monospace: (families === "monospace" && regularFont) || measured !== undefined,
      regularFont,
      fontContext,
      ...(authored === undefined ? {} : { authoredFont: authored }),
      ...(computedLineHeight === undefined ? {} : { computedLineHeight }),
      lineHeight,
      letterSpacing: this.spacing(node, "letter-spacing", refs, parent?.letterSpacing ?? zero),
      wordSpacing: this.spacing(node, "word-spacing", refs, parent?.wordSpacing ?? zero),
      align:
        this.slot(node, "text-align") === undefined &&
        (node.tag === "button" || (node.tag === "input" && ["button", "submit", "reset"].includes(node.attributes.get("type")?.toLowerCase() ?? "")))
          ? "center"
          : this.word(node, "text-align", "start", ["start", "end", "left", "right", "center"], parent?.align ?? "start"),
      whiteSpace: whiteSpace(this, node, parent),
      breakWords: this.word(node, "overflow-wrap", "normal", ["normal", "anywhere", "break-word"], parent?.breakWords, ["word-wrap"]),
      wordBreak: this.word(node, "word-break", "normal", ["normal", "keep-all", "break-all", "break-word"], parent?.wordBreak),
      hyphens: this.word(node, "hyphens", "manual", ["manual", "none", "auto"], parent?.hyphens),
      transform: this.word(node, "text-transform", "none", ["none", "uppercase", "lowercase"], parent?.transform),
      ...(indent === undefined ? {} : { indent }),
    }
    this.#text.set(node, boxText)
    return boxText
  }

  refs(node: DocumentElement, percent?: Dimension): LengthReferences {
    const { fontSize, rootSize, zeroAdvance } = this.text(node)
    return { ...(percent === undefined ? {} : { percent }), vw: this.g.vw, vh: this.g.vh, em: fontSize, rem: rootSize, ch: zeroAdvance }
  }

  dimension(node: DocumentElement, property: string, aliases: readonly string[], basis?: Dimension, fallback?: Dimension): Dimension | undefined {
    const refs = this.refs(node, basis)
    const read = this.styles(node).read(property, aliases, (tokens) => {
      if (property.startsWith("max-") && tokens.length === 1 && isIdent(tokens[0], "none")) return unset
      if (basis === undefined && tokens.some((token) => isSymbol(token, "%"))) return unset
      return cssLength(tokens, "vw", basis !== undefined, true, refs)
    })
    if (read.kind === "missing") return fallback
    const value = this.get(node, read, "auto" as const)
    return value === "auto" ? undefined : this.g.resolve(value)
  }

  edge(node: DocumentElement, group: "inset" | "padding" | "margin", side: Side, basis: Dimension, fallback?: Dimension): Dimension | undefined {
    const ctx = { direction: this.text(node).direction, lengths: this.refs(node, basis) }
    const result = boxEdge(this.styles(node), group, side, "vw", false, ctx)
    if (result.kind === "unset") return group === "inset" ? undefined : zero
    if (result.kind === "value" && result.value === "auto") return undefined
    const value = this.get<CssLength | undefined>(
      node,
      result.kind === "value" && result.value !== "auto" ? valueOf(result.value) : result.kind === "unknown" ? result : unset,
      undefined
    )
    return value === undefined ? fallback : this.g.resolve(value)
  }

  border(node: DocumentElement, side: Side, defaultBorderWidth?: number): Dimension {
    const context: BoxEdgeContext = {
      direction: this.text(node).direction,
      lengths: this.refs(node),
      borderKeywords: { thin: 1, medium: 3, thick: 5 },
      ...(defaultBorderWidth === undefined ? {} : { defaultBorderWidth }),
    }
    return this.g.resolve(this.get(node, borderWidth(this.styles(node), side, context), [{ expression: zero, constraints: [] }]))
  }
}
