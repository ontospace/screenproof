import { cssWide, invalid, unset, unknown, valueOf, type Reading } from "../cascade"
import type { DocumentElement } from "../document"
import { blockEdges, constrainedSize, contentSize, decorationHeight, decorationWidth, inlineEdges, type BoxInput, type BoxStyle } from "../reflow/box-model"
import type { ContentFlow, FlowLayout, PositionedBox } from "../reflow/flow"
import { LayoutUnsupported, minus, plus, scale, zero, type Dimension } from "../reflow/geometry"
import { cssText, cssWords, isSymbol } from "../syntax"
import { placeGrid, type PlacedGridItem } from "./grid-placement"
import { alignOffset, dimensionTracks, getRange, implicitTracks, type Align, type Alignment, type Contribution } from "./grid-sizing"
import { autoTracks, gridGap, gridTemplate, type Axis, type GridRange, type GridTrack } from "./grid-values"

const alignment = (flow: FlowLayout, node: DocumentElement, axis: Axis, stage: "content" | "items" | "self", fallback: Align): Alignment => {
  const property = `${axis === "column" ? "justify" : "align"}-${stage}`
  const shorthand = `place-${stage}`
  const selected = flow.styles.styles(node).read(property, [shorthand], (tokens, declaration): Reading<Alignment> => {
    const type = cssWide(tokens)
    if (type === "initial" || type === "unset" || type === "revert") return unset
    if (type !== undefined) return unknown(`CSS '${property}: ${type}' needs the parent alignment cascade.`)
    const words = cssWords(tokens).map(cssText)
    if (words.some((word) => word.includes("baseline"))) return unknown("Grid baseline alignment needs baseline-sharing groups.")
    const choices: Alignment[] = []
    for (let i = 0; i < words.length; i++) {
      const prefix = words[i] === "safe" || words[i] === "unsafe" ? words[i++] : undefined
      const value = words[i] as Align
      if (!["normal", "stretch", "start", "end", "self-start", "self-end", "center", "left", "right", "space-between", "space-around", "space-evenly", "auto"].includes(value))
        return invalid
      choices.push({ value, safe: prefix === "safe" })
    }
    if (choices.length === 0 || choices.length > (declaration.property === shorthand ? 2 : 1)) return invalid
    return valueOf(choices[axis === "column" && declaration.property === shorthand && choices.length === 2 ? 1 : 0]!)
  })
  return flow.styles.get(node, selected, { value: fallback, safe: false })
}

const itemAlign = (flow: FlowLayout, node: DocumentElement, parent: BoxStyle, axis: Axis): Alignment => {
  const self = alignment(flow, node, axis, "self", "auto")
  const effective = self.value === "auto" ? alignment(flow, parent.node, axis, "items", "normal") : self
  if (axis === "column" && parent.direction !== flow.styles.text(node).direction) {
    if (effective.value === "self-start") return { ...effective, value: "end" }
    if (effective.value === "self-end") return { ...effective, value: "start" }
  }
  if (["space-between", "space-around", "space-evenly"].includes(effective.value)) throw new LayoutUnsupported(node, "Grid item alignment cannot distribute multiple subjects.")
  return effective
}

const wantsStretch = (align: Alignment, node: DocumentElement): boolean => align.value === "stretch" || (align.value === "normal" && !["img", "video", "canvas"].includes(node.tag))

const itemOffset = (flow: FlowLayout, style: BoxStyle, available: Dimension, outer: Dimension, align: Alignment, axis: Axis, direction: BoxStyle["direction"]): Dimension => {
  const inline = axis === "column"
  const leading = style.margin[inline ? (direction === "ltr" ? "left" : "right") : "top"]
  const trailing = style.margin[inline ? (direction === "ltr" ? "right" : "left") : "bottom"]
  const room = minus(minus(available, outer), plus(leading ?? zero, trailing ?? zero))
  if (leading === undefined || trailing === undefined) {
    if (leading !== undefined) return leading
    return scale(trailing === undefined ? 0.5 : 1, flow.g.max(zero, room))
  }
  return plus(leading, alignOffset(flow, align, room, inline ? direction : "ltr", 1).start)
}

const needsItemContribution = (tracks: readonly GridTrack[], range: GridRange, start: number, definite: boolean): boolean =>
  tracks.slice(range.start - start, range.start - start + range.span).some(({ min, max }) => min.kind !== "fixed" || (max.kind !== "fixed" && (max.kind !== "flex" || !definite)))

const intrinsicWidth = (flow: FlowLayout, member: PlacedGridItem, input: BoxInput): Contribution => {
  const node = member.node
  const chosen = flow.styles.slot(node, "width", ["inline-size"])
  if (chosen?.some((token) => isSymbol(token, "%"))) throw new LayoutUnsupported(node, "A percentage-size item affects the intrinsic width of its own grid track.")
  const style = flow.nodeStyle(node, input)
  const declared = style.declaredWidth
  const measure =
    declared === undefined ? flow.intrinsic(node, input) : { min: contentSize(flow.styles, style, declared, "width"), max: contentSize(flow.styles, style, declared, "width") }
  const edges = plus(decorationWidth(style), inlineEdges(style.margin))
  return { member, min: plus(edges, constrainedSize(flow.styles, style, measure.min, "width")), max: plus(edges, constrainedSize(flow.styles, style, measure.max, "width")) }
}

/** Track placement stays logical; the final boxes are physical coordinates. */
export const gridFlow = (flow: FlowLayout, parent: BoxStyle, input: BoxInput): ContentFlow => {
  if (parent.display === "inline-grid" && parent.declaredWidth === undefined)
    throw new LayoutUnsupported(parent.node, "An intrinsic inline grid needs shrink-to-fit track contributions in its parent context.")
  const inlineGap = gridGap(flow, parent, "column", input.width)
  const blockGap = gridGap(flow, parent, "row", input.height)
  const template = gridTemplate(flow, parent, input, inlineGap, blockGap)
  const placement = placeGrid(flow, parent, template)
  const columns = implicitTracks("column", placement.column, template.column.tracks, autoTracks(flow, parent.node, "column", input.width), placement.items)
  const rows = implicitTracks("row", placement.row, template.row.tracks, autoTracks(flow, parent.node, "row", input.height), placement.items)
  const contribution = placement.items.filter((item) => needsItemContribution(columns, item.column, placement.column.start, true)).map((item) => intrinsicWidth(flow, item, input))
  const inline = dimensionTracks(
    flow,
    parent,
    "column",
    input.width,
    inlineGap,
    placement.column,
    columns,
    contribution,
    alignment(flow, parent.node, "column", "content", "normal")
  )
  const rowMeasurements = placement.items.flatMap((item) => {
    if (!needsItemContribution(rows, item.row, placement.row.start, input.height !== undefined)) return []
    const area = getRange(inline, item.column)
    const justify = itemAlign(flow, item.node, parent, "column")
    const base = { width: area.size }
    const style = flow.nodeStyle(item.node, base)
    const first = flow.box(item.node, base, { blockified: true, inlineAtomic: !wantsStretch(justify, item.node) }, style)
    const required = plus(first.height, blockEdges(style.margin))
    return [{ member: item, min: required, max: required }]
  })
  const block = dimensionTracks(flow, parent, "row", input.height, blockGap, placement.row, rows, rowMeasurements, alignment(flow, parent.node, "row", "content", "normal"))
  const children: PositionedBox[] = []
  for (const item of placement.items) {
    const { node } = item
    const horizontal = getRange(inline, item.column)
    const vertical = getRange(block, item.row)
    const base = { width: horizontal.size, height: vertical.size }
    const style = flow.nodeStyle(node, base)
    const justify = itemAlign(flow, node, parent, "column")
    const align = itemAlign(flow, node, parent, "row")
    const stretchWidth = style.declaredWidth === undefined && style.margin.left !== undefined && style.margin.right !== undefined && wantsStretch(justify, node)
    const stretchHeight = style.declaredHeight === undefined && style.margin.top !== undefined && style.margin.bottom !== undefined && wantsStretch(align, node)
    const width = stretchWidth ? flow.g.max(zero, minus(base.width, plus(inlineEdges(style.margin), decorationWidth(style)))) : undefined
    const height = stretchHeight ? flow.g.max(zero, minus(base.height, plus(blockEdges(style.margin), decorationHeight(style)))) : undefined
    const box = flow.box(
      node,
      base,
      { blockified: true, inlineAtomic: !stretchWidth, ...(width === undefined ? {} : { width }), ...(height === undefined ? {} : { height }) },
      style
    )
    const logicalX = plus(horizontal.start, itemOffset(flow, style, horizontal.size, box.width, justify, "column", parent.direction))
    const x = parent.direction === "ltr" ? logicalX : minus(minus(input.width, logicalX), box.width)
    const y = plus(vertical.start, itemOffset(flow, style, vertical.size, box.height, align, "row", parent.direction))
    const relative = flow.positioned(node, style.position, base)
    children.push({ box, x: plus(x, relative.x), y: plus(y, relative.y), grid: { row: item.row.start, column: item.column.start } })
  }
  const first = children[0]
  return { children, ink: [], height: input.height ?? block.total, baseline: first === undefined ? zero : plus(first.y, first.box.baseline) }
}
