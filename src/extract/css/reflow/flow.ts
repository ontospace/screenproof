import {
  blockEdges,
  calcRatio,
  constrainedSize,
  contentSize,
  decorationHeight,
  decorationWidth,
  inlineEdges,
  styledBox,
  xInset,
  yInset,
  type BoxInput,
  type BoxStyle,
  type NaturalMedia,
  type Rect,
} from "./box-model"
import type { CssDocument, DocumentElement } from "../document"
import { LayoutUnsupported, minus, plus, scale, sum, zero, type Dimension } from "./geometry"
import type { ElementStyles } from "./styles"
import { TextGeometry, textControlValue, type InlineInput } from "./text"
import { normalFlow } from "./normal-flow"
import { flexFlow } from "./flex"
import { margin, type FlowMargins } from "./margins"

export interface FlowText {
  readonly node: DocumentElement
  readonly value: string
  readonly rect: Rect
  readonly line: number
}

export interface LocalBox {
  readonly style: BoxStyle
  readonly width: Dimension
  readonly height: Dimension
  readonly baseline: Dimension
  readonly content: Rect
  readonly children: readonly PositionedBox[]
  readonly ink: readonly FlowText[]
  readonly clampBottom?: Dimension
  readonly margins: FlowMargins
}

export interface PositionedBox {
  readonly box: LocalBox
  readonly x: Dimension
  readonly y: Dimension
  readonly viewportFixed?: boolean
  readonly line?: number
  readonly grid?: { readonly row: number; readonly column: number }
}

export interface ContentFlow {
  readonly children: readonly PositionedBox[]
  readonly ink: readonly FlowText[]
  readonly height: Dimension
  readonly baseline: Dimension
  readonly clampBottom?: Dimension
  readonly margins?: FlowMargins
}

export interface LayoutBox {
  readonly style: BoxStyle
  readonly node: DocumentElement
  readonly outer: Rect
  readonly content: Rect
  readonly padding: Rect
  readonly parent?: LayoutBox
  readonly line?: number
  readonly grid?: { readonly row: number; readonly column: number }
  readonly viewportFixed: boolean
  readonly clampBottom?: Dimension
}

export interface LayoutText extends FlowText {
  readonly box: LayoutBox
}

export interface LayoutScene {
  readonly root: LayoutBox
  readonly boxes: readonly LayoutBox[]
  readonly text: readonly LayoutText[]
}

export interface LayoutOptions {
  readonly expansionFactor?: number
  readonly vertical?: boolean
  readonly intrinsicMedia?: ReadonlyMap<DocumentElement, NaturalMedia>
  readonly grid?: (flow: FlowLayout, parent: BoxStyle, available: BoxInput) => ContentFlow
  readonly nativeContents?: "outer"
}

export interface ChildPlacement {
  readonly width?: Dimension
  readonly height?: Dimension
  readonly blockified?: boolean
  readonly inlineAtomic?: boolean
}

type FlowItem = InlineInput<LocalBox> | { readonly kind: "block" | "out-of-flow"; readonly node: DocumentElement; readonly display: string }
type ContentItem = { readonly kind: "element"; readonly node: DocumentElement } | { readonly kind: "text"; readonly value: string }

const replaced = new Set(["img", "video", "canvas", "audio", "input", "textarea", "select", "meter", "progress"])
const translation = (rect: Rect, x: Dimension, y: Dimension): Rect => ({ ...rect, x: plus(rect.x, x), y: plus(rect.y, y) })

export class FlowLayout {
  readonly text: TextGeometry
  readonly vertical: boolean
  readonly #active = new Set<DocumentElement>()
  readonly #boxStyles = new Map<DocumentElement, Map<BoxInput, BoxStyle>>()
  constructor(
    readonly document: CssDocument,
    readonly styles: ElementStyles,
    readonly options: LayoutOptions
  ) {
    this.text = new TextGeometry(styles, options.expansionFactor ?? 1, document.textIsDecoded === true)
    this.vertical = options.vertical !== false
  }

  get g() {
    return this.styles.g
  }

  get viewport(): BoxInput {
    return { width: this.g.vw, height: this.g.vh }
  }

  private content(node: DocumentElement): readonly ContentItem[] {
    const chunks = this.document.text?.get(node) ?? []
    let cursor = 0
    const out: ContentItem[] = []
    for (let index = 0; index <= node.children.length; index += 1) {
      for (; cursor < chunks.length && chunks[cursor]!.beforeChild <= index; cursor += 1) out.push({ kind: "text", value: chunks[cursor]!.value })
      const child = node.children[index]
      if (child !== undefined) out.push({ kind: "element", node: child })
    }
    return out
  }

  nodeStyle(node: DocumentElement, input: BoxInput, display = this.styles.display(node)): BoxStyle {
    const byBasis = this.#boxStyles.get(node) ?? new Map<BoxInput, BoxStyle>()
    const prior = byBasis.get(input)
    if (prior !== undefined) return prior
    const result = styledBox(this.styles, node, input, display)
    this.#boxStyles.set(node, byBasis)
    byBasis.set(input, result)
    return result
  }

  positioned(node: DocumentElement, position: BoxStyle["position"], containing: BoxInput): { readonly x: Dimension; readonly y: Dimension } {
    if (position === "static") return { x: zero, y: zero }
    const direction = this.styles.text(node.parent ?? node).direction
    const left = this.styles.edge(node, "inset", "left", containing.width)
    const right = this.styles.edge(node, "inset", "right", containing.width)
    const top = this.styles.edge(node, "inset", "top", containing.height ?? zero)
    const bottom = this.styles.edge(node, "inset", "bottom", containing.height ?? zero)
    if (position === "sticky" && [left, right, top, bottom].some((edge) => edge !== undefined))
      throw new LayoutUnsupported(node, "Sticky inset offsets depend on the scroll position and sticky containing block.")
    if (position !== "relative") return { x: zero, y: zero }
    const x = direction === "rtl" && right !== undefined ? scale(-1, right) : (left ?? scale(-1, right ?? zero))
    return { x, y: top ?? scale(-1, bottom ?? zero) }
  }

  private inlineSafe(node: DocumentElement): void {
    const position = this.styles.word(node, "position", "static", ["static", "relative", "sticky"])
    if (position !== "static") throw new LayoutUnsupported(node, "Relative insets of a fragmented inline element need per-line box origins.")
    for (const property of [
      "padding",
      "padding-inline",
      "padding-left",
      "padding-right",
      "border",
      "border-inline",
      "border-left",
      "border-right",
      "border-style",
      "border-left-style",
      "border-right-style",
      "margin",
      "margin-inline",
      "margin-left",
      "margin-right",
    ]) {
      const chosen = this.styles.slot(node, property)
      if (chosen !== undefined && !chosen.every((token) => token.kind === "space" || ["0", "px", "none", "initial", "unset"].includes(token.value)))
        throw new LayoutUnsupported(node, "Decorated non-atomic inline fragments need per-line edge placement.")
    }
    for (const [property, allowed] of [
      ["vertical-align", ["baseline"]],
      ["float", ["none"]],
      ["transform", ["none"]],
      ["filter", ["none"]],
      ["perspective", ["none"]],
      ["clip-path", ["none"]],
      ["contain", ["none"]],
      ["content-visibility", ["visible"]],
    ] as const) {
      const word = this.styles.slot(node, property)
      if (
        word !== undefined &&
        !(allowed as readonly string[]).includes(
          word
            .map((token) => token.text)
            .join("")
            .trim()
            .toLowerCase()
        )
      )
        throw new LayoutUnsupported(node, `Inline '${property}' needs fragmented box layout.`)
    }
  }

  flowItems(node: DocumentElement, input: BoxInput): readonly FlowItem[] {
    const out: FlowItem[] = []
    const contentValue = textControlValue(node)
    if (contentValue !== undefined) return [{ kind: "text", node, value: contentValue }]
    for (const item of this.content(node)) {
      if (item.kind === "text") {
        out.push({ ...item, node })
        continue
      }
      const child = item.node
      const display = this.styles.display(child)
      if (display === "none") continue
      if (child.tag === "br" && display === "inline") {
        out.push({ kind: "hard-break" })
        continue
      }
      if (child.tag === "wbr" && display === "inline") {
        out.push({ kind: "soft-break" })
        continue
      }
      if (display === "contents") {
        if (replaced.has(child.tag)) throw new LayoutUnsupported(child, "display:contents on a replaced element needs its element-specific box generation rule.")
        this.checkContent(child)
        out.push(...this.flowItems(child, input))
        continue
      }
      const position = this.styles.word(child, "position", "static", ["static", "relative", "absolute", "fixed", "sticky"])
      if (position === "fixed" || position === "absolute") out.push({ kind: "out-of-flow", node: child, display })
      else if (display === "inline" && !replaced.has(child.tag)) {
        if (this.styles.text(child).direction !== this.styles.text(node).direction)
          throw new LayoutUnsupported(child, "Mixed-direction inline fragments need Unicode bidi placement.")
        this.inlineSafe(child)
        this.checkContent(child)
        out.push(...this.flowItems(child, input))
      } else if (display.startsWith("inline")) {
        const styled = this.nodeStyle(child, input, display)
        const nested = this.box(child, input, { inlineAtomic: true }, styled)
        const marginTop = styled.margin.top ?? zero
        const marginBottom = styled.margin.bottom ?? zero
        out.push({
          kind: "atom",
          node: child,
          value: nested,
          width: plus(nested.width, inlineEdges(styled.margin)),
          height: sum([marginTop, nested.height, marginBottom]),
          baseline: plus(marginTop, nested.baseline),
        })
      } else out.push({ kind: "block", node: child, display })
    }
    return out
  }

  private checkContent(node: DocumentElement): void {
    const contents = this.styles.slot(node, "content")
    if (
      contents !== undefined &&
      !["none", "normal", "initial", "unset"].includes(
        contents
          .map((token) => token.value)
          .join("")
          .toLowerCase()
      )
    )
      throw new LayoutUnsupported(node, "Authored generated or replaced content needs its emitted text and inline boxes.")
  }

  intrinsic(node: DocumentElement, input: BoxInput): { readonly min: Dimension; readonly max: Dimension } {
    if (replaced.has(node.tag) && textControlValue(node) === undefined) {
      const declared = this.nodeStyle(node, input).declaredWidth
      if (declared !== undefined) return { min: declared, max: declared }
      const natural = this.options.intrinsicMedia?.get(node)
      if (natural !== undefined) return { min: natural.width, max: natural.width }
      throw new LayoutUnsupported(node, `Intrinsic width of <${node.tag}> requires supplied media or native control geometry.`)
    }
    const items = this.flowItems(node, input)
    let min = zero
    let max = zero
    let group: InlineInput<LocalBox>[] = []
    const flush = (): void => {
      if (group.length === 0) return
      const measured = this.text.intrinsic(this.text.segments(group, node))
      min = this.g.max(min, measured.min)
      max = this.g.max(max, measured.max)
      group = []
    }
    for (const item of items) {
      if (item.kind === "out-of-flow") continue
      if (item.kind !== "block") {
        if (item.kind === "text" || item.kind === "atom" || item.kind === "hard-break" || item.kind === "soft-break") group.push(item)
        continue
      }
      flush()
      const child = this.nodeStyle(item.node, input, item.display)
      if (child.declaredWidth === undefined && (child.display === "flex" || child.display === "grid"))
        throw new LayoutUnsupported(child.node, "Intrinsic contribution of a nested flex/grid box needs its own sizing pass.")
      const intrinsic =
        child.declaredWidth === undefined
          ? this.intrinsic(child.node, input)
          : { min: contentSize(this.styles, child, child.declaredWidth, "width"), max: contentSize(this.styles, child, child.declaredWidth, "width") }
      const over = plus(decorationWidth(child), inlineEdges(child.margin))
      min = this.g.max(min, plus(over, constrainedSize(this.styles, child, intrinsic.min, "width")))
      max = this.g.max(max, plus(over, constrainedSize(this.styles, child, intrinsic.max, "width")))
    }
    flush()
    return { min, max }
  }

  blockX(parent: BoxStyle, child: BoxStyle, containing: Dimension, occupied: Dimension): Dimension {
    const left = child.margin.left
    const right = child.margin.right
    const remaining = minus(minus(containing, occupied), inlineEdges(child.margin))
    if (left === undefined || right === undefined) {
      const distributable = this.g.max(zero, remaining)
      if (left === undefined && right === undefined) return parent.direction === "ltr" ? scale(0.5, distributable) : minus(minus(containing, occupied), scale(0.5, distributable))
      if (left === undefined) return parent.direction === "ltr" ? distributable : minus(minus(containing, occupied), right ?? zero)
      if (right === undefined && parent.direction === "rtl") return minus(minus(containing, occupied), distributable)
    }
    return parent.direction === "ltr" ? (left ?? zero) : minus(minus(containing, occupied), right ?? zero)
  }

  private prepare(
    node: DocumentElement,
    basis: BoxInput,
    style: BoxStyle,
    placement: ChildPlacement
  ): { readonly width: Dimension; readonly height?: Dimension; readonly isReplaced: boolean } {
    const isReplaced = replaced.has(node.tag) && textControlValue(node) === undefined
    const native = isReplaced && !["img", "video", "canvas"].includes(node.tag)
    if (native && !(this.options.nativeContents === "outer" || (node.tag === "input" && !node.attributes.has("value") && !node.attributes.has("placeholder"))))
      throw new LayoutUnsupported(node, `Native <${node.tag}> requires a control value and user-agent content model.`)
    const media = isReplaced ? this.options.intrinsicMedia?.get(node) : undefined
    const preferred = isReplaced && style.ratio?.preferNatural !== false ? (media?.ratio ?? style.ratio) : style.ratio
    let width = placement.width ?? (style.declaredWidth === undefined ? undefined : contentSize(this.styles, style, style.declaredWidth, "width"))
    let height = placement.height ?? (style.declaredHeight === undefined ? undefined : contentSize(this.styles, style, style.declaredHeight, "height"))
    if (media?.unknownRatio && style.ratio?.preferNatural !== false && (width === undefined ? height !== undefined : height === undefined && this.vertical))
      throw new LayoutUnsupported(node, "The used auto dimension depends on an unknown natural aspect ratio.")
    if (width === undefined && height !== undefined && preferred !== undefined && (isReplaced || placement.inlineAtomic === true))
      width = calcRatio(this.styles, node, "width", height, preferred)
    if (width === undefined && isReplaced) width = media?.width
    if (width === undefined && isReplaced) throw new LayoutUnsupported(node, `Intrinsic width of <${node.tag}> is not in the document snapshot.`)
    const available = this.g.max(zero, minus(minus(basis.width, inlineEdges(style.margin)), decorationWidth(style)))
    if (width === undefined && (placement.inlineAtomic === true || (style.display.startsWith("inline") && placement.blockified !== true))) {
      const intrinsic = this.intrinsic(node, basis)
      width = this.g.max(intrinsic.min, this.g.min(intrinsic.max, available))
    }
    width = constrainedSize(this.styles, style, width ?? available, "width")
    if (height === undefined && preferred !== undefined) height = calcRatio(this.styles, node, "height", width, preferred)
    if (height === undefined && isReplaced) height = media?.height
    if (height === undefined && isReplaced && this.vertical) throw new LayoutUnsupported(node, `Intrinsic height of <${node.tag}> is not in the document snapshot.`)
    if (height !== undefined) height = constrainedSize(this.styles, style, height, "height")
    return { width, isReplaced, ...(height === undefined ? {} : { height }) }
  }

  box(node: DocumentElement, basis: BoxInput, placement: ChildPlacement = {}, authored = this.nodeStyle(node, basis)): LocalBox {
    const style = placement.blockified && !authored.createsFlowRoot ? { ...authored, createsFlowRoot: true } : authored
    this.g.spend()
    if (this.#active.has(node)) throw new LayoutUnsupported(node, "Intrinsic and used sizes depend cyclically on this layout box.")
    this.#active.add(node)
    try {
      this.checkContent(node)
      const dimensions = this.prepare(node, basis, style, placement)
      const input = { width: dimensions.width, ...(dimensions.height === undefined ? {} : { height: dimensions.height }) }
      if ((style.display === "grid" || style.display === "inline-grid") && this.options.grid === undefined)
        throw new LayoutUnsupported(node, "Grid track sizing and item placement need a layout track model.")
      if (style.clamp !== undefined && (style.display === "flex" || style.display === "inline-flex"))
        throw new LayoutUnsupported(node, "Line clamping of flex content needs the working flex formatting context.")
      const flow: ContentFlow = dimensions.isReplaced
        ? { children: [], ink: [], height: zero, baseline: zero }
        : style.display === "flex" || style.display === "inline-flex"
          ? flexFlow(this, style, input)
          : (style.display === "grid" || style.display === "inline-grid") && this.options.grid !== undefined
            ? this.options.grid(this, style, input)
            : normalFlow(this, style, input)
      const height = dimensions.height ?? constrainedSize(this.styles, style, flow.height, "height")
      const width = input.width
      const outerHeight = plus(height, decorationHeight(style))
      const outerWidth = plus(width, decorationWidth(style))
      return {
        style,
        width: outerWidth,
        height: outerHeight,
        baseline:
          style.overflowX === "visible" && style.overflowY === "visible" && !dimensions.isReplaced && (flow.children.length > 0 || flow.ink.length > 0)
            ? plus(yInset(style), flow.baseline)
            : outerHeight,
        content: { x: xInset(style), y: yInset(style), width, height },
        children: flow.children,
        ink: flow.ink,
        margins: flow.margins ?? { before: margin(this.g, style.margin.top), after: margin(this.g, style.margin.bottom), through: false },
        ...(flow.clampBottom === undefined ? {} : { clampBottom: flow.clampBottom }),
      }
    } finally {
      this.#active.delete(node)
    }
  }

  flexItems(node: DocumentElement): readonly DocumentElement[] {
    const items: DocumentElement[] = []
    for (const item of this.content(node)) {
      if (item.kind === "text") {
        if ([...item.value].some((char) => ![" ", "\t", "\r", "\n", "\f"].includes(char)))
          throw new LayoutUnsupported(node, "Anonymous flex items require an independent intrinsic text item.")
      } else {
        const display = this.styles.display(item.node)
        if (display === "contents") items.push(...this.flexItems(item.node))
        else if (display !== "none") items.push(item.node)
      }
    }
    return items
  }
}

export const layoutDocument = (document: CssDocument, styles: ElementStyles, options: LayoutOptions = {}): LayoutScene | undefined => {
  if (styles.display(document.root) === "none") return undefined
  const flow = new FlowLayout(document, styles, options)
  const rootStyle = flow.nodeStyle(document.root, flow.viewport)
  const root = flow.box(document.root, flow.viewport, {}, rootStyle)
  const boxes: LayoutBox[] = []
  const text: LayoutText[] = []
  const visit = (entry: PositionedBox, originX: Dimension, originY: Dimension, parent?: LayoutBox): LayoutBox => {
    const { box, line } = entry
    const viewportFixed = entry.viewportFixed === true
    const x = viewportFixed ? entry.x : plus(originX, entry.x)
    const y = viewportFixed ? entry.y : plus(originY, entry.y)
    const content = translation(box.content, x, y)
    const style = box.style
    const padding = {
      x: plus(x, style.border.left),
      y: plus(y, style.border.top),
      width: plus(content.width, inlineEdges(style.padding)),
      height: plus(content.height, blockEdges(style.padding)),
    }
    const frame: LayoutBox = {
      node: style.node,
      style,
      outer: { x, y, width: box.width, height: box.height },
      content,
      padding,
      viewportFixed,
      ...(line === undefined ? {} : { line }),
      ...(entry.grid === undefined ? {} : { grid: entry.grid }),
      ...(parent === undefined ? {} : { parent }),
      ...(box.clampBottom === undefined ? {} : { clampBottom: plus(content.y, box.clampBottom) }),
    }
    boxes.push(frame)
    for (const part of box.ink) text.push({ ...part, box: frame, rect: translation(part.rect, content.x, content.y) })
    for (const child of box.children) visit(child, content.x, content.y, frame)
    return frame
  }
  const initial = visit({ box: root, x: rootStyle.margin.left ?? zero, y: rootStyle.margin.top ?? zero }, zero, zero)
  return { root: initial, boxes, text }
}
