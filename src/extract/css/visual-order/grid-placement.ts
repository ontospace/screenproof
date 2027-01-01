import { cssWide, invalid, unset, unknown, valueOf, type Reading } from "../cascade"
import type { DocumentElement } from "../document"
import type { BoxStyle } from "../reflow/box-model"
import type { FlowLayout } from "../reflow/flow"
import { LayoutUnsupported } from "../reflow/geometry"
import { cssExactNumber } from "../scalar"
import { isIdent, isSymbol, splitCss, type CssToken } from "../syntax"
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

const gridLine = (tokens: readonly CssToken[]): Reading<GridLine> => {
  const wide = cssWide(tokens)
  if (wide === "initial" || wide === "unset" || wide === "revert") return unset
  if (wide !== undefined) return unknown(`Grid line '${wide}' needs the parent placement cascade.`)
  const terms = tokens.filter((token) => token.kind !== "space")
  if (terms.length === 1 && isIdent(terms[0], "auto")) return valueOf(automatic)
  const span = terms.some((token) => isIdent(token, "span"))
  const n = terms.find((token) => token.kind === "number")
  const index = n === undefined ? undefined : cssExactNumber(n.value, 0, 1000)
  if (n !== undefined && (index === undefined || index === 0 || !Number.isInteger(index))) return unknown(`Grid line index '${n.text}' needs a nonzero bounded CSS integer.`)
  const names = terms.filter((token) => token.kind === "ident" && !isIdent(token, "span"))
  if (names.length > 1 || terms.length !== names.length + Number(n !== undefined) + Number(span)) return invalid
  const name = names[0]?.value
  if (span) {
    if (name !== undefined) return unknown(`Named grid span '${name}' needs named-line search across the implicit grid.`)
    return index !== undefined && index < 0 ? invalid : valueOf({ kind: "span", count: index ?? 1 })
  }
  if (name !== undefined) return valueOf({ kind: "name", value: { name, ...(index === undefined ? {} : { index }) } })
  return index === undefined ? invalid : valueOf({ kind: "line", index })
}

const isDefaultName = (tokens: readonly CssToken[] | undefined): boolean => tokens?.length === 1 && tokens[0]?.kind === "ident" && !isIdent(tokens[0], "span")

const readLine = (flow: FlowLayout, node: DocumentElement, axis: Axis, side: Side): GridLine => {
  const property = `grid-${axis}-${side}`
  const shorthand = `grid-${axis}`
  const result = flow.styles.styles(node).read(property, [shorthand, "grid-area"], (tokens, declaration) => {
    if (declaration.property === property || cssWide(tokens) !== undefined) return gridLine(tokens)
    const parts = splitCss(tokens, (token) => isSymbol(token, "/"))
    const area = declaration.property === "grid-area"
    if (parts.length > (area ? 4 : 2) || parts.some((part) => part.length === 0)) return invalid
    const start = area && axis === "column" ? 1 : 0
    const end = area ? start + 2 : 1
    const first = parts[start] ?? (start === 1 && isDefaultName(parts[0]) ? parts[0] : undefined)
    const last = parts[end] ?? (isDefaultName(first) ? first : undefined)
    const selected = side === "start" ? first : last
    return selected === undefined ? valueOf(automatic) : gridLine(selected)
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
    const words = tokens.filter((token) => token.kind !== "space").map((token) => token.value.toLowerCase())
    if (declaration.property === "grid") {
      if (words.includes("auto-flow")) return unknown("The grid auto-flow shorthand needs implicit track lowering.")
      return unset
    }
    if (
      words.length > 2 ||
      new Set(words).size !== words.length ||
      words.some((word) => !["column", "row", "dense"].includes(word)) ||
      (words.includes("row") && words.includes("column"))
    )
      return invalid
    return valueOf({ axis: words.includes("column") ? ("column" as const) : ("row" as const), dense: words.includes("dense") })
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
