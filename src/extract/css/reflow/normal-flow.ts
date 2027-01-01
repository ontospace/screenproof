import type { DocumentElement } from "../document"
import { blockEdges, decorationHeight, decorationWidth, inlineEdges, yInset, type BoxInput, type BoxStyle } from "./box-model"
import type { ContentFlow, FlowLayout, FlowText, LocalBox, PositionedBox } from "./flow"
import { LayoutUnsupported, minus, plus, sum, zero, type Dimension } from "./geometry"
import type { InlineInput } from "./text"
import { margin, mergeMargins, usedMargin, type MarginStrut } from "./margins"

const placePositioned = (flow: FlowLayout, parent: BoxStyle, input: BoxInput, automaticHeight: Dimension, node: DocumentElement, display: string): PositionedBox => {
  const position = flow.styles.word(node, "position", "static", ["static", "absolute", "fixed"])
  if (position === "absolute" && parent.position === "static") throw new LayoutUnsupported(node, "Absolute positioning needs a modeled immediate positioned containing block.")
  const fixed = position === "fixed"
  const basis = fixed ? flow.viewport : { width: plus(input.width, inlineEdges(parent.padding)), height: plus(input.height ?? automaticHeight, blockEdges(parent.padding)) }
  const child = flow.nodeStyle(node, basis, display)
  const left = flow.styles.edge(node, "inset", "left", basis.width)
  const right = flow.styles.edge(node, "inset", "right", basis.width)
  const top = flow.styles.edge(node, "inset", "top", basis.height ?? zero)
  const bottom = flow.styles.edge(node, "inset", "bottom", basis.height ?? zero)
  if ((left === undefined && right === undefined) || (top === undefined && bottom === undefined && flow.vertical))
    throw new LayoutUnsupported(node, "An automatic positioned origin depends on its static position.")
  if (Object.values(child.margin).some((value) => value === undefined)) throw new LayoutUnsupported(node, "Absolute auto margins need positioned inset reconciliation.")
  const stretch = (near: Dimension, far: Dimension, extent: Dimension, margins: Dimension, edges: Dimension): Dimension =>
    flow.g.max(zero, minus(minus(minus(minus(extent, near), far), margins), edges))
  const forcedWidth =
    child.declaredWidth === undefined && left !== undefined && right !== undefined
      ? stretch(left, right, basis.width, inlineEdges(child.margin), decorationWidth(child))
      : undefined
  const forcedHeight =
    child.declaredHeight === undefined && top !== undefined && bottom !== undefined
      ? stretch(top, bottom, basis.height ?? zero, blockEdges(child.margin), decorationHeight(child))
      : undefined
  const nested = flow.box(
    node,
    basis,
    {
      inlineAtomic: forcedWidth === undefined && child.declaredWidth === undefined,
      ...(forcedWidth === undefined ? {} : { width: forcedWidth }),
      ...(forcedHeight === undefined ? {} : { height: forcedHeight }),
    },
    child
  )
  const fromRight = right !== undefined && (left === undefined || parent.direction === "rtl")
  const x = fromRight ? minus(minus(minus(basis.width, right), nested.width), child.margin.right ?? zero) : plus(left ?? zero, child.margin.left ?? zero)
  const y = top !== undefined ? plus(top, child.margin.top ?? zero) : minus(minus(minus(basis.height ?? zero, bottom ?? zero), nested.height), child.margin.bottom ?? zero)
  return {
    box: nested,
    x: fixed ? x : minus(x, parent.padding.left),
    y: fixed ? y : minus(y, parent.padding.top),
    ...(fixed ? { viewportFixed: true } : {}),
  }
}

export const normalFlow = (flow: FlowLayout, style: BoxStyle, input: BoxInput): ContentFlow => {
  const children: PositionedBox[] = []
  const ink: FlowText[] = []
  let inline: InlineInput<LocalBox>[] = []
  let y = zero
  let baseline = zero
  let line = 0
  let clampBottom: Dimension | undefined
  let pending: MarginStrut | undefined
  let before = margin(flow.g, style.margin.top)
  let after = margin(flow.g, style.margin.bottom)
  let atStart = true
  let allThrough = true
  const topEligible = flow.vertical && !style.createsFlowRoot && flow.g.atMost(yInset(style), zero)
  const bottomEligible =
    flow.vertical &&
    !style.createsFlowRoot &&
    style.declaredHeight === undefined &&
    (style.minHeight === undefined || flow.g.atMost(style.minHeight, zero)) &&
    flow.g.atMost(plus(style.padding.bottom, style.border.bottom), zero)
  const commit = (strut: MarginStrut): void => {
    if (atStart && topEligible) before = mergeMargins(flow.g, before, strut)
    else if (flow.vertical) y = plus(y, usedMargin(strut))
  }
  const outOfFlow: { readonly node: DocumentElement; readonly display: string }[] = []
  const flush = (): void => {
    if (inline.length === 0) return
    const segments = flow.text.segments(inline, style.node)
    const lines = flow.text.layout(style.node, segments, input.width, flow.vertical, line === 0 && children.length === 0)
    inline = []
    if (lines.lines.length === 0) return
    if (pending !== undefined && flow.vertical) y = plus(y, usedMargin(pending))
    pending = undefined
    atStart = false
    allThrough = false
    for (const [index, row] of lines.lines.entries()) {
      if (style.clamp !== undefined && line + index + 1 === style.clamp) clampBottom = plus(y, row.bottom)
    }
    for (const placement of lines.pieces) {
      const localY = plus(y, placement.y)
      const part = placement.part
      if (part.kind === "text") {
        ink.push({ node: part.node, value: part.value, line: line + placement.line, rect: { x: placement.x, y: localY, width: part.width, height: placement.height } })
      } else {
        const child = part.value
        const offset = flow.positioned(child.style.node, child.style.position, input)
        children.push({
          box: child,
          x: sum([placement.x, child.style.margin.left ?? zero, offset.x]),
          y: sum([localY, child.style.margin.top ?? zero, offset.y]),
          line: line + placement.line,
        })
      }
    }
    line += lines.lines.length
    baseline = plus(y, lines.lastBaseline)
    y = plus(y, lines.height)
  }
  for (const item of flow.flowItems(style.node, input)) {
    flow.g.spend()
    if (item.kind === "out-of-flow") {
      outOfFlow.push(item)
      continue
    }
    if (item.kind !== "block") {
      if (item.kind === "text" || item.kind === "atom" || item.kind === "hard-break" || item.kind === "soft-break") inline.push(item)
      continue
    }
    if (style.clamp !== undefined) throw new LayoutUnsupported(style.node, "Nested block line clamping requires propagation of line counts into descendants.")
    flush()
    const child = flow.nodeStyle(item.node, input, item.display)
    const nested = flow.box(item.node, input, {}, child)
    const offset = flow.positioned(item.node, child.position, input)
    const collapsed = pending === undefined ? nested.margins.before : mergeMargins(flow.g, pending, nested.margins.before)
    if (nested.margins.through) {
      // An empty through-collapsing box has no painted block extent.
      const emptyPosition = flow.vertical && !(atStart && topEligible) ? plus(y, usedMargin(collapsed)) : y
      children.push({ box: nested, x: plus(flow.blockX(style, child, input.width, nested.width), offset.x), y: plus(emptyPosition, offset.y) })
      if (atStart && topEligible) {
        before = mergeMargins(flow.g, before, collapsed)
        pending = undefined
      } else pending = collapsed
      continue
    }
    commit(collapsed)
    atStart = false
    allThrough = false
    children.push({ box: nested, x: plus(flow.blockX(style, child, input.width, nested.width), offset.x), y: plus(y, offset.y) })
    baseline = plus(y, nested.baseline)
    y = plus(y, nested.height)
    pending = nested.margins.after
  }
  flush()
  if (pending !== undefined) {
    if (bottomEligible) after = mergeMargins(flow.g, after, pending)
    else if (flow.vertical) y = plus(y, usedMargin(pending))
  }
  const through = allThrough && topEligible && bottomEligible && flow.g.atMost(y, zero)
  if (through) {
    before = mergeMargins(flow.g, before, after)
    after = before
  }
  if (style.clamp !== undefined && line > style.clamp && clampBottom === undefined) throw new LayoutUnsupported(style.node, "Cannot identify the final unclipped line.")
  const height = clampBottom ?? y
  for (const item of outOfFlow) children.push(placePositioned(flow, style, input, height, item.node, item.display))
  return { children, ink, height, baseline, margins: { before, after, through }, ...(clampBottom === undefined ? {} : { clampBottom }) }
}
