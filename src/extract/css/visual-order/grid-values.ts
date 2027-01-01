import type { GridTemplateAreas, TrackBreadth as TypedBreadth, TrackRepeat, TrackSize, TrackSizing } from "lightningcss"
import { lConst } from "../../../check/layout/constraints"
import { typedValue } from "../../../lang/css/declaration"
import { authoredNumbers, typedNumbers, type AuthoredNumbers } from "../../../lang/css/math"
import type { DocumentElement } from "../document"
import { cssLength, typedLength } from "../lengths"
import type { BoxInput, BoxStyle } from "../reflow/box-model"
import type { FlowLayout } from "../reflow/flow"
import { LayoutUnsupported, plus, scale, sum, zero, type Dimension } from "../reflow/geometry"
import { cssExactNumber } from "../scalar"
import { cssText, cssWords, isIdent, type CssToken } from "../syntax"
import { cssWide, unset, unknown, valueOf, type Reading } from "../cascade"

export type Axis = "row" | "column"
export const gridLimit = 32

export type TrackBreadth =
  | { readonly kind: "fixed"; readonly value: Dimension }
  | { readonly kind: "flex"; readonly weight: number }
  | { readonly kind: "auto" | "min-content" | "max-content" }
export interface GridTrack {
  readonly min: TrackBreadth
  readonly max: TrackBreadth
  readonly autoFit?: true
  readonly collapsed?: true
}
export interface GridRange {
  readonly start: number
  readonly span: number
}
interface NamedArea {
  readonly row: GridRange
  readonly column: GridRange
}
export interface TrackList {
  readonly tracks: readonly GridTrack[]
  readonly names: ReadonlyMap<string, readonly number[]>
}
export interface GridTemplate {
  readonly row: TrackList
  readonly column: TrackList
  readonly areas: ReadonlyMap<string, NamedArea>
}

const autoBreadth = { kind: "auto" } as const
export const autoTrack: GridTrack = { min: autoBreadth, max: autoBreadth }

/** A typed grid value with the authored numbers of its declaration. */
interface Authored<Value> {
  readonly value: Value
  readonly numbers: AuthoredNumbers
}
const authored = <Value>(value: Value, tokens: readonly CssToken[]): Authored<Value> => ({ value, numbers: authoredNumbers(tokens, typedNumbers(value)) })

const unsupported = (node: DocumentElement, message: string): never => {
  throw new LayoutUnsupported(node, message)
}

const rawTrack = (flow: FlowLayout, node: DocumentElement, breadth: TypedBreadth, numbers: AuthoredNumbers, extent: Dimension | undefined): TrackBreadth => {
  if (breadth.type === "flex") {
    const lexeme = numbers.decimal(breadth.value, "fr")
    const weight = lexeme === undefined ? undefined : cssExactNumber(lexeme, 0, 1000)
    if (weight !== undefined && weight >= 0) return { kind: "flex", weight }
  } else if (breadth.type === "length") {
    const length = typedLength(breadth.value, { axis: "vw", allowPercent: extent !== undefined, refs: flow.styles.refs(node, extent), numbers })
    const negative = typedNumbers(breadth.value).length === 1 && typedNumbers(breadth.value)[0]!.value < 0
    if (length !== undefined && !negative) return { kind: "fixed", value: flow.g.max(zero, flow.g.resolve(length)) }
  } else return { kind: breadth.type }
  return unsupported(node, "A grid track needs a supported definite or intrinsic breadth.")
}

const track = (flow: FlowLayout, node: DocumentElement, size: TrackSize, numbers: AuthoredNumbers, extent: Dimension | undefined): GridTrack => {
  if (size.type === "fit-content") return unsupported(node, "A grid fit-content() track needs a supported definite or intrinsic breadth.")
  if (size.type === "min-max") {
    const min = rawTrack(flow, node, size.min, numbers, extent)
    const max = rawTrack(flow, node, size.max, numbers, extent)
    if (min.kind === "flex") return unsupported(node, "A grid minimum track breadth cannot be flexible.")
    return { min, max }
  }
  const breadth = rawTrack(flow, node, size.value, numbers, extent)
  return { min: breadth.kind === "flex" ? autoBreadth : breadth, max: breadth }
}

const repeatCount = (flow: FlowLayout, node: DocumentElement, repeated: readonly GridTrack[], fixed: readonly GridTrack[], extent: Dimension, gap: Dimension): number => {
  if (repeated.length === 0) return unsupported(node, "An automatic grid repeat needs a nonempty fixed-breadth pattern.")
  const floor = (entry: GridTrack): Dimension => {
    const min = entry.min.kind === "fixed" ? entry.min.value : undefined
    const max = entry.max.kind === "fixed" ? entry.max.value : undefined
    if (min === undefined && max === undefined) return unsupported(node, "An automatic grid repeat has a track without a definite counting breadth.")
    const size = min === undefined ? max! : max === undefined ? min : flow.g.max(min, max)
    return flow.g.max(lConst(1), size)
  }
  const pattern = sum(repeated.map(floor))
  const outside = sum(fixed.map(floor))
  const fits = (count: number): boolean => flow.g.atMost(plus(plus(outside, scale(count, pattern)), scale(count * repeated.length + fixed.length - 1, gap)), extent)
  let lo = 1
  let hi = Math.floor((gridLimit - fixed.length) / repeated.length)
  if (hi < lo || fits(hi + 1)) return unsupported(node, `Automatic grid repetition exceeds ${gridLimit} placed tracks.`)
  while (lo < hi) {
    const candidate = Math.ceil((lo + hi) / 2)
    if (fits(candidate)) lo = candidate
    else hi = candidate - 1
  }
  return lo
}

const readTrackList = (flow: FlowLayout, node: DocumentElement, sizing: Authored<TrackSizing> | undefined, extent: Dimension | undefined, repeatGap: Dimension): TrackList => {
  const tracks: GridTrack[] = []
  const names = new Map<string, number[]>()
  if (sizing === undefined || sizing.value.type === "none") return { tracks, names }
  const { numbers } = sizing
  const { items, lineNames } = sizing.value
  const addNames = (lines: readonly string[] | undefined): void => {
    for (const name of lines ?? []) {
      const indexes = names.get(name) ?? []
      if (!indexes.includes(tracks.length)) indexes.push(tracks.length)
      names.set(name, indexes)
    }
  }
  const add = (entry: GridTrack): void => {
    if (tracks.length >= gridLimit) return unsupported(node, `Grid placement is bounded to ${gridLimit} tracks per axis.`)
    tracks.push(entry)
  }
  const pattern = ({ trackSizes }: TrackRepeat): readonly GridTrack[] => trackSizes.map((size) => track(flow, node, size, numbers, extent))
  const count = (repeat: TrackRepeat): number => {
    if (repeat.count.type === "number") {
      if (repeat.count.value < 1 || repeat.count.value > gridLimit) return unsupported(node, "A grid repeat() count must be a bounded positive integer or an automatic repeat.")
      return repeat.count.value
    }
    if (extent === undefined) return unsupported(node, "An automatic grid repeat needs a definite available size and cannot be nested.")
    const automatic = items.filter((item) => item.type === "track-repeat" && item.value.count.type !== "number")
    if (automatic.length !== 1) return unsupported(node, "Only one automatic grid repetition is allowed on an axis.")
    const outside = items.flatMap((item): readonly GridTrack[] => {
      if (item.type === "track-size") return [track(flow, node, item.value, numbers, extent)]
      return item.value.count.type === "number" ? Array.from({ length: count(item.value) }, () => pattern(item.value as TrackRepeat)).flat() : []
    })
    return repeatCount(flow, node, pattern(repeat), outside, extent, repeatGap)
  }
  for (const [index, item] of items.entries()) {
    addNames(lineNames[index])
    if (item.type === "track-size") add(track(flow, node, item.value, numbers, extent))
    else {
      const repeated = pattern(item.value)
      const autoFit = item.value.count.type === "auto-fit"
      for (let left = count(item.value); left > 0; left -= 1) {
        for (const [at, entry] of repeated.entries()) {
          addNames(item.value.lineNames[at])
          add(autoFit ? { ...entry, autoFit: true } : entry)
        }
        addNames(item.value.lineNames[repeated.length])
      }
    }
  }
  addNames(lineNames[items.length])
  return { tracks, names }
}

type TemplateSlot = "rows" | "columns" | "areas"
type TemplateValue = { readonly rows: TrackSizing; readonly columns: TrackSizing; readonly areas: GridTemplateAreas }

const gridValue = <Slot extends TemplateSlot>(flow: FlowLayout, node: DocumentElement, slot: Slot): Authored<TemplateValue[Slot]> | undefined => {
  const property = `grid-template-${slot}` as const
  const result = flow.styles.styles(node).read(property, ["grid-template", "grid"], (tokens, declaration): Reading<Authored<TemplateValue[Slot]>> => {
    const type = cssWide(tokens)
    if (type === "initial" || type === "unset" || type === "revert") return unset
    if (type !== undefined) return unknown(`CSS '${property}: ${type}' needs the parent grid cascade.`)
    const text = cssText(tokens)
    const shorthand = declaration.property === "grid" ? "grid" : "grid-template"
    const typed = (declaration.property === property ? typedValue(property, text) : typedValue(shorthand, text)?.[slot]) as TemplateValue[Slot] | undefined
    return typed === undefined ? unknown(`Grid value '${text}' needs additional template or auto-flow lowering.`) : valueOf(authored(typed, tokens))
  })
  return flow.styles.get(node, result, undefined)
}

const namedAreas = (node: DocumentElement, template: GridTemplateAreas | undefined): { areas: ReadonlyMap<string, NamedArea>; height: number; width: number } => {
  if (template === undefined || template.type === "none") return { areas: new Map(), height: 0, width: 0 }
  const width = template.columns
  const height = template.areas.length / width
  if (width === 0 || width > gridLimit || height > gridLimit || !Number.isInteger(height))
    return unsupported(node, "Named grid areas require same-width, nonempty rows within the grid track bound.")
  const cells = Array.from({ length: height }, (_, row) => template.areas.slice(row * width, (row + 1) * width))
  const ranges = new Map<string, readonly [number, number, number, number]>()
  for (const [row, columns] of cells.entries())
    for (const [column, name] of columns.entries()) {
      if (name === null) continue
      const [top, left, bottom, right] = ranges.get(name) ?? [row, column, row, column]
      ranges.set(name, [Math.min(row, top), Math.min(column, left), Math.max(row, bottom), Math.max(column, right)])
    }
  const areas = new Map<string, NamedArea>()
  for (const [name, [top, left, bottom, right]] of ranges) {
    for (let row = top; row <= bottom; row++)
      for (let column = left; column <= right; column++) {
        if (cells[row]?.[column] !== name) return unsupported(node, `Named grid area '${name}' is not rectangular.`)
      }
    areas.set(name, { row: { start: top, span: bottom - top + 1 }, column: { start: left, span: right - left + 1 } })
  }
  return { areas, height, width }
}

const padTracks = (list: TrackList, count: number): TrackList => {
  if (count <= list.tracks.length) return list
  return { ...list, tracks: [...list.tracks, ...Array.from({ length: count - list.tracks.length }, () => autoTrack)] }
}

export const gridTemplate = (flow: FlowLayout, parent: BoxStyle, input: BoxInput, inlineGap: Dimension, blockGap: Dimension): GridTemplate => {
  const node = parent.node
  const column = readTrackList(flow, node, gridValue(flow, node, "columns"), input.width, inlineGap)
  const row = readTrackList(flow, node, gridValue(flow, node, "rows"), input.height, blockGap)
  const { areas, height, width } = namedAreas(node, gridValue(flow, node, "areas")?.value)
  return { row: padTracks(row, height), column: padTracks(column, width), areas }
}

export const autoTracks = (flow: FlowLayout, node: DocumentElement, axis: Axis, extent: Dimension | undefined): readonly GridTrack[] => {
  const property = axis === "column" ? "grid-auto-columns" : "grid-auto-rows"
  const chosen = flow.styles.styles(node).read(property, ["grid"], (tokens, declaration): Reading<Authored<readonly TrackSize[]>> => {
    const type = cssWide(tokens)
    if (type === "initial" || type === "unset" || type === "revert") return unset
    if (type !== undefined) return unknown(`CSS '${property}: ${type}' needs the parent grid cascade.`)
    const text = cssText(tokens)
    const sizes = declaration.property === "grid" ? typedValue("grid", text)?.[axis === "column" ? "autoColumns" : "autoRows"] : typedValue(property, text)
    return sizes === undefined ? unknown(`Grid value '${text}' needs auto-track lowering.`) : valueOf(authored(sizes, tokens))
  })
  const list = flow.styles.get(node, chosen, undefined)
  return list === undefined || list.value.length === 0 ? [autoTrack] : list.value.map((size) => track(flow, node, size, list.numbers, extent))
}

export const gridGap = (flow: FlowLayout, parent: BoxStyle, axis: Axis, extent: Dimension | undefined): Dimension => {
  const node = parent.node
  const property = axis === "column" ? "column-gap" : "row-gap"
  const result = flow.styles.styles(node).read(property, ["gap", "grid-gap", `grid-${property}`], (raw, declaration): Reading<Dimension> => {
    const type = cssWide(raw)
    if (type === "initial" || type === "unset" || type === "revert") return unset
    if (type !== undefined) return unknown(`CSS '${property}: ${type}' needs the parent gap cascade.`)
    const words = cssWords(raw)
    const shorthand = declaration.property === "gap" || declaration.property === "grid-gap"
    if (words.length === 0 || words.length > (shorthand ? 2 : 1)) return unknown(`Cannot lower grid gap '${cssText(raw)}'.`)
    const part = words[axis === "column" && shorthand && words.length === 2 ? 1 : 0]!
    if (part.length === 1 && isIdent(part[0], "normal")) return valueOf(zero)
    const measure = cssLength(part, "vw", extent !== undefined, true, flow.styles.refs(node, extent))
    return measure.kind === "value" && measure.value !== "auto" ? valueOf(flow.g.resolve(measure.value)) : unknown(`Cannot lower grid gap '${cssText(raw)}'.`)
  })
  return flow.styles.get(node, result, zero)
}
