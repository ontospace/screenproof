import type { GridLine as TypedLine } from "lightningcss"
import { typedValue } from "../../../lang/css/declaration"
import { cssWide, invalid, unset, unknown, valueOf, type Reading } from "../cascade"
import type { DocumentElement } from "../document"
import type { BoxStyle } from "../reflow/box-model"
import type { FlowLayout } from "../reflow/flow"
import { LayoutUnsupported } from "../reflow/geometry"
import { cssText, isIdent, isSymbol } from "../syntax"
import { gridLimit, type Axis, type GridRange, type GridTemplate } from "./grid-values"
import { orderProperty } from "./styles"

type Side = "start" | "end"
interface NamedLine {
  readonly name: string
  readonly index?: number
}
type GridLine =
  | { readonly kind: "auto" }
  | { readonly kind: "line"; readonly index: number }
  | { readonly kind: "name"; readonly value: NamedLine }
  | { readonly kind: "span"; readonly count: number }
const automatic = { kind: "auto" } as const
interface AxisRequest {
  readonly start?: number
  readonly span: number
}
interface GridRequest {
  readonly node: DocumentElement
  readonly row: AxisRequest
  readonly column: AxisRequest
}
export interface PlacedGridItem {
  readonly node: DocumentElement
  readonly row: GridRange
  readonly column: GridRange
}
export interface GridPlacement {
  readonly items: readonly PlacedGridItem[]
  readonly row: GridRange
  readonly column: GridRange
}

const gridLine = (line: TypedLine): Reading<GridLine> => {
  if (line.type === "auto") return valueOf(automatic)
  if (line.type === "area") return valueOf({ kind: "name", value: { name: line.name } })
  const { index } = line
  const name = line.name ?? undefined
  if (index === 0 || !Number.isInteger(index) || Math.abs(index) > 1000) return unknown(`Grid line index '${index}' needs a nonzero bounded CSS integer.`)
  if (line.type === "line") return valueOf(name === undefined ? { kind: "line", index } : { kind: "name", value: { name, index } })
  if (name !== undefined) return unknown(`Named grid span '${name}' needs named-line search across the implicit grid.`)
  return index < 0 ? invalid : valueOf({ kind: "span", count: index })
}

const readLine = (flow: FlowLayout, node: DocumentElement, axis: Axis, side: Side): GridLine => {
  const property = `grid-${axis}-${side}` as const
  const shorthand = `grid-${axis}` as const
  const result = flow.styles.styles(node).read(property, [shorthand, "grid-area"], (tokens, declaration): Reading<GridLine> => {
    const wide = cssWide(tokens)
    if (wide === "initial" || wide === "unset" || wide === "revert") return unset
    if (wide !== undefined) return unknown(`Grid line '${wide}' needs the parent placement cascade.`)
    const text = cssText(tokens)
    const line =
      declaration.property === "grid-area"
        ? typedValue("grid-area", text)?.[`${axis}${side === "start" ? "Start" : "End"}`]
        : declaration.property === shorthand
          ? typedValue(shorthand, text)?.[side]
          : typedValue(property, text)
    if (line !== undefined) return gridLine(line)
    return tokens.some((token) => isSymbol(token, "(") || isIdent(token, "span")) ? unknown(`Grid line '${text}' needs CSS value resolution.`) : invalid
  })
  return flow.styles.get(node, result, automatic)
}

const lineIndex = (line: GridLine, node: DocumentElement, axis: Axis, side: Side, template: GridTemplate): number | undefined => {
  const list = template[axis]
  if (line.kind === "line") return line.index > 0 ? line.index - 1 : list.tracks.length + 1 + line.index
  if (line.kind !== "name") return undefined
  const { name, index } = line.value
  const area = template.areas.get(name)?.[axis]
  if (area !== undefined && index === undefined) return side === "start" ? area.start : area.start + area.span
  const matches = list.names.get(`${name}-${side}`) ?? list.names.get(name) ?? []
  const result = matches.at(index === undefined ? 0 : index > 0 ? index - 1 : index)
  if (result === undefined) throw new LayoutUnsupported(node, `Named grid line '${name}' indexes a line outside the recognized explicit track list.`)
  return result
}

const requestAxis = (flow: FlowLayout, node: DocumentElement, axis: Axis, template: GridTemplate): AxisRequest => {
  const start = readLine(flow, node, axis, "start")
  const end = readLine(flow, node, axis, "end")
  const from = lineIndex(start, node, axis, "start", template)
  const to = lineIndex(end, node, axis, "end", template)
  if (from !== undefined && to !== undefined && from !== to) return { start: Math.min(from, to), span: Math.abs(to - from) }
  if (from !== undefined) return { start: from, span: end.kind === "span" ? end.count : 1 }
  if (to !== undefined) {
    const span = start.kind === "span" ? start.count : 1
    return { start: to - span, span }
  }
  return { span: start.kind === "span" ? start.count : end.kind === "span" ? end.count : 1 }
}

const autoFlow = (flow: FlowLayout, node: DocumentElement): { readonly axis: Axis; readonly dense: boolean } => {
  const value = flow.styles.styles(node).read("grid-auto-flow", ["grid"], (tokens, declaration) => {
    const wide = cssWide(tokens)
    if (wide === "initial" || wide === "unset" || wide === "revert") return unset
    if (wide !== undefined) return unknown(`Grid auto flow '${wide}' needs the parent cascade.`)
    const text = cssText(tokens)
    // lightningcss does not read a lone `dense`, which means `row dense`.
    const flowText = tokens.length === 1 && isIdent(tokens[0], "dense") ? "row dense" : text
    const typed = declaration.property === "grid" ? typedValue("grid", text)?.autoFlow : typedValue("grid-auto-flow", flowText)
    if (typed === undefined) return declaration.property === "grid" ? unknown(`Grid shorthand '${text}' needs implicit track lowering.`) : invalid
    return valueOf({ axis: typed.direction, dense: typed.dense })
  })
  return flow.styles.get(node, value, { axis: "row", dense: false })
}

const startOf = (requests: readonly GridRequest[], axis: Axis): number => requests.reduce((start, item) => Math.min(start, item[axis].start ?? 0), 0)
const stopOf = (requests: readonly GridRequest[], axis: Axis, explicit: number): number =>
  requests.reduce((end, item) => Math.max(end, (item[axis].start ?? end - item[axis].span) + item[axis].span), explicit)

/** CSS Grid auto-placement, transposed for column flow. Explicit overlaps stay
 * occupied, and sparse versus dense cursors visit different feasible cells. */
export const placeGrid = (flow: FlowLayout, parent: BoxStyle, template: GridTemplate): GridPlacement => {
  const profile = autoFlow(flow, parent.node)
  const major = profile.axis
  const minor = major === "row" ? "column" : "row"
  const order = flow.styles.styles
  const candidates = flow
    .flexItems(parent.node)
    .map((node) => {
      const position = flow.styles.word(node, "position", "static", ["static", "relative", "absolute", "fixed", "sticky"])
      if (position === "absolute" || position === "fixed") throw new LayoutUnsupported(node, "Out-of-flow grid children need grid lines in their positioned containing block.")
      return { node, rank: orderProperty(order, node, "order"), row: requestAxis(flow, node, "row", template), column: requestAxis(flow, node, "column", template) }
    })
    .sort((a, b) => a.rank - b.rank || a.node.order - b.node.order)
  const majorStart = startOf(candidates, major)
  const minorStart = startOf(candidates, minor)
  let majorStop = stopOf(candidates, major, template[major].tracks.length)
  let minorStop = stopOf(candidates, minor, template[minor].tracks.length)
  const placed = new Map<GridRequest, PlacedGridItem>()
  const occupied = new Set<string>()
  const limit = (item: GridRequest, high: number, wide: number): void => {
    if (high - majorStart > gridLimit || wide - minorStart > gridLimit) throw new LayoutUnsupported(item.node, `Implicit grid placement exceeds ${gridLimit} tracks per axis.`)
  }
  const free = (item: GridRequest, top: number, left: number): boolean => {
    const bottom = top + item[major].span
    const right = left + item[minor].span
    limit(item, bottom, right)
    flow.g.spend()
    for (let i = top; i < bottom; i++) for (let j = left; j < right; j++) if (occupied.has(`${i}:${j}`)) return false
    return true
  }
  const place = (item: GridRequest, top: number, left: number): void => {
    const tall = item[major].span
    const wide = item[minor].span
    limit(item, top + tall, left + wide)
    majorStop = Math.max(majorStop, top + tall)
    minorStop = Math.max(minorStop, left + wide)
    const first = { start: top, span: tall }
    const second = { start: left, span: wide }
    placed.set(item, { node: item.node, row: major === "row" ? first : second, column: major === "row" ? second : first })
    for (let i = top; i < top + tall; i++) for (let j = left; j < left + wide; j++) occupied.add(`${i}:${j}`)
  }
  for (const item of candidates) if (item[major].start !== undefined && item[minor].start !== undefined) place(item, item[major].start, item[minor].start)
  const lockedCursors = new Map<number, number>()
  for (const item of candidates) {
    const top = item[major].start
    if (top === undefined || placed.has(item)) continue
    let left = profile.dense ? minorStart : (lockedCursors.get(top) ?? minorStart)
    while (!free(item, top, left)) left++
    place(item, top, left)
    lockedCursors.set(top, left + item[minor].span)
  }
  // The CSS algorithm establishes the implicit minor-track range before the
  // remaining items advance the two-dimensional placement cursor.
  for (const item of candidates) if (!placed.has(item)) minorStop = Math.max(minorStop, minorStart + item[minor].span)
  let top = majorStart
  let left = minorStart
  for (const item of candidates) {
    if (placed.has(item)) continue
    const explicit = item[minor].start
    if (profile.dense) {
      top = majorStart
      left = explicit ?? minorStart
    } else if (explicit !== undefined) {
      if (explicit < left) top++
      left = explicit
    }
    if (explicit !== undefined) {
      while (!free(item, top, left)) top++
    } else {
      while (left + item[minor].span > minorStop || !free(item, top, left)) {
        if (left + item[minor].span > minorStop) {
          top++
          limit(item, top + item[major].span, minorStop)
          left = minorStart
        } else left++
      }
    }
    place(item, top, left)
  }
  const a = { start: majorStart, span: majorStop - majorStart }
  const b = { start: minorStart, span: minorStop - minorStart }
  return { items: candidates.map((item) => placed.get(item)!), row: major === "row" ? a : b, column: major === "row" ? b : a }
}
