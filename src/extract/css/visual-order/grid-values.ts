import { lConst } from "../../../check/layout/constraints"
import type { DocumentElement } from "../document"
import { cssLength } from "../lengths"
import type { BoxInput, BoxStyle } from "../reflow/box-model"
import type { FlowLayout } from "../reflow/flow"
import { LayoutUnsupported, plus, scale, sum, zero, type Dimension } from "../reflow/geometry"
import { cssExactNumber } from "../scalar"
import { cssText, cssWords, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken } from "../syntax"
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
const delim =
  (char: string) =>
  (token: CssToken): boolean =>
    isSymbol(token, char)
const neutral = (tokens: readonly CssToken[]): boolean => tokens.length === 1 && isIdent(tokens[0], "none")

const unsupported = (node: DocumentElement, message: string): never => {
  throw new LayoutUnsupported(node, message)
}

const rawTrack = (flow: FlowLayout, node: DocumentElement, tokens: readonly CssToken[], extent: Dimension | undefined): TrackBreadth => {
  const keyword = tokens.length === 1 && tokens[0]?.kind === "ident" ? tokens[0].value.toLowerCase() : undefined
  if (keyword === "auto" || keyword === "min-content" || keyword === "max-content") return { kind: keyword }
  if (tokens.length === 2 && tokens[0]?.kind === "number" && isIdent(tokens[1], "fr") && tokens[1]?.gap !== true) {
    const weight = cssExactNumber(tokens[0].value, 0, 1000)
    if (weight !== undefined && weight >= 0) return { kind: "flex", weight }
  }
  const read = cssLength(tokens, "vw", extent !== undefined, true, flow.styles.refs(node, extent))
  if (read.kind === "value" && read.value !== "auto") return { kind: "fixed", value: flow.g.resolve(read.value) }
  return unsupported(node, `Grid track '${cssText(tokens)}' needs a supported definite or intrinsic breadth.`)
}

const track = (flow: FlowLayout, node: DocumentElement, tokens: readonly CssToken[], extent: Dimension | undefined): GridTrack => {
  if (isIdent(tokens[0], "minmax") && isSymbol(tokens[1], "(") && matchingEnd(tokens, 1) === tokens.length - 1) {
    const terms = splitCss(tokens.slice(2, -1), delim(","))
    if (terms.length !== 2) return unsupported(node, "A grid minmax() track needs one minimum and one maximum.")
    const min = rawTrack(flow, node, terms[0]!, extent)
    const max = rawTrack(flow, node, terms[1]!, extent)
    if (min.kind === "flex") return unsupported(node, "A grid minimum track breadth cannot be flexible.")
    return { min, max }
  }
  const breadth = rawTrack(flow, node, tokens, extent)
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

const readTrackList = (flow: FlowLayout, node: DocumentElement, value: readonly CssToken[], extent: Dimension | undefined, repeatGap?: Dimension): TrackList => {
  const tracks: GridTrack[] = []
  const names = new Map<string, number[]>()
  const addName = (name: string, index: number): void => {
    const lines = names.get(name) ?? []
    if (!lines.includes(index)) lines.push(index)
    names.set(name, lines)
  }
  const visit = (tokens: readonly CssToken[], depth: number): void => {
    if (depth > 12) return unsupported(node, "Grid track repetition exceeded 12 nesting levels.")
    for (const word of cssWords(tokens)) {
      if (tracks.length >= gridLimit) return unsupported(node, `Grid placement is bounded to ${gridLimit} tracks per axis.`)
      if (isSymbol(word[0], "[") && matchingEnd(word, 0) === word.length - 1) {
        for (const name of trimCss(word.slice(1, -1))) {
          if (name.kind === "space") continue
          if (name.kind !== "ident") return unsupported(node, "A grid line name is not a CSS identifier.")
          addName(name.value, tracks.length)
        }
      } else if (isIdent(word[0], "repeat") && isSymbol(word[1], "(") && matchingEnd(word, 1) === word.length - 1) {
        const terms = splitCss(word.slice(2, -1), delim(","))
        const head = terms[0]
        const first = head?.length === 1 ? head[0] : undefined
        const count = first?.kind === "number" ? cssExactNumber(first.value, 0, gridLimit) : undefined
        const autoFit = isIdent(first, "auto-fit")
        if (terms.length === 2 && (autoFit || isIdent(first, "auto-fill"))) {
          if (depth !== 0 || repeatGap === undefined || extent === undefined)
            return unsupported(node, "An automatic grid repeat needs a definite available size and cannot be nested.")
          const pattern = readTrackList(flow, node, terms[1]!, extent)
          const outside = cssWords(value)
            .filter((term) => cssText(term) !== cssText(word))
            .flatMap((part) => readTrackList(flow, node, part, extent).tracks)
          if (cssWords(value).filter((term) => cssText(term) === cssText(word)).length !== 1) return unsupported(node, "Only one automatic grid repetition is allowed on an axis.")
          const count = repeatCount(flow, node, pattern.tracks, outside, extent, repeatGap)
          for (let i = 0; i < count; i++) {
            const offset = tracks.length
            for (const [name, indexes] of pattern.names) for (const index of indexes) addName(name, index + offset)
            tracks.push(...pattern.tracks.map((entry) => (autoFit ? { ...entry, autoFit: true as const } : entry)))
          }
        } else {
          if (terms.length !== 2 || count === undefined || count <= 0 || !Number.isInteger(count))
            return unsupported(node, "A grid repeat() count must be a bounded positive integer or an automatic repeat.")
          for (let i = 0; i < count; i++) visit(terms[1]!, depth + 1)
        }
      } else tracks.push(track(flow, node, word, extent))
    }
  }
  if (!neutral(value)) visit(value, 0)
  return { tracks, names }
}

const templateWords = (
  tokens: readonly CssToken[]
): { readonly rows?: readonly CssToken[]; readonly columns?: readonly CssToken[]; readonly areas?: readonly CssToken[] } | undefined => {
  if (neutral(tokens)) return {}
  const terms = splitCss(tokens, delim("/"))
  if (terms.length !== 2 || terms.some((part) => part.length === 0)) return undefined
  const rowPart = terms[0]!
  if (!rowPart.some((token) => token.kind === "string")) return { rows: rowPart, columns: terms[1]! }
  const sizes: CssToken[] = []
  const areas: CssToken[] = []
  const words = cssWords(rowPart)
  let awaitingSize = false
  const append = (word: readonly CssToken[]): void => {
    const first = word[0]!
    if (sizes.length > 0) sizes.push({ kind: "space", line: first.line, value: " ", text: " " })
    sizes.push(...word)
  }
  const fill = (token: CssToken): void => append([{ ...token, kind: "ident", value: "auto", text: "auto" }])
  for (const word of words) {
    const first = word[0]!
    if (first.kind === "string") {
      if (awaitingSize) fill(first)
      areas.push(first)
      awaitingSize = true
      continue
    }
    if (awaitingSize && isSymbol(first, "[")) fill(first)
    append(word)
    awaitingSize = false
  }
  if (awaitingSize) fill(rowPart[0]!)
  return { rows: trimCss(sizes), columns: terms[1]!, areas }
}

const gridValue = (flow: FlowLayout, node: DocumentElement, property: string): readonly CssToken[] | undefined => {
  const result = flow.styles.styles(node).read(property, ["grid-template", "grid"], (tokens, declaration): Reading<readonly CssToken[]> => {
    const type = cssWide(tokens)
    if (type === "initial" || type === "unset" || type === "revert") return unset
    if (type !== undefined) return unknown(`CSS '${property}: ${type}' needs the parent grid cascade.`)
    if (declaration.property === property) return valueOf(tokens)
    const parts = templateWords(tokens)
    if (parts === undefined) return unknown(`Grid shorthand '${cssText(tokens)}' needs additional template or auto-flow lowering.`)
    if (declaration.property === "grid-template" && !property.startsWith("grid-template-")) return unset
    const slot = property.endsWith("columns") ? parts.columns : property.endsWith("rows") ? parts.rows : parts.areas
    return slot === undefined ? unset : valueOf(slot)
  })
  return flow.styles.get(node, result, undefined)
}

const cellNames = (line: string): string[] => {
  const names: string[] = []
  let token = ""
  const flush = (): void => {
    if (token !== "") names.push([...token].every((ch) => ch === ".") ? "." : token)
    token = ""
  }
  for (const char of line) {
    if ([" ", "\n", "\t", "\r", "\f"].includes(char)) flush()
    else {
      if (token !== "" && token.startsWith(".") !== (char === ".")) flush()
      token += char
    }
  }
  flush()
  return names
}

const namedAreas = (node: DocumentElement, tokens: readonly CssToken[]): { areas: ReadonlyMap<string, NamedArea>; height: number; width: number } => {
  if (neutral(tokens) || tokens.length === 0) return { areas: new Map(), height: 0, width: 0 }
  const rows = tokens.filter((token) => token.kind !== "space")
  if (rows.some((token) => token.kind !== "string")) return unsupported(node, "Grid template area rows must be static strings.")
  const cells = rows.map((row) => cellNames(row.value))
  const width = cells[0]?.length ?? 0
  if (width === 0 || width > gridLimit || cells.length > gridLimit || cells.some((row) => row.length !== width || row.some((name) => name === "")))
    return unsupported(node, "Named grid areas require same-width, nonempty rows within the grid track bound.")
  const ranges = new Map<string, readonly [number, number, number, number]>()
  for (const [row, columns] of cells.entries())
    for (const [column, name] of columns.entries()) {
      if (name === ".") continue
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
  return { areas, height: rows.length, width }
}

const padTracks = (list: TrackList, count: number): TrackList => {
  if (count <= list.tracks.length) return list
  return { ...list, tracks: [...list.tracks, ...Array.from({ length: count - list.tracks.length }, () => autoTrack)] }
}

export const gridTemplate = (flow: FlowLayout, parent: BoxStyle, input: BoxInput, inlineGap: Dimension, blockGap: Dimension): GridTemplate => {
  const node = parent.node
  const column = readTrackList(flow, node, gridValue(flow, node, "grid-template-columns") ?? [], input.width, inlineGap)
  const row = readTrackList(flow, node, gridValue(flow, node, "grid-template-rows") ?? [], input.height, blockGap)
  const { areas, height, width } = namedAreas(node, gridValue(flow, node, "grid-template-areas") ?? [])
  return { row: padTracks(row, height), column: padTracks(column, width), areas }
}

export const autoTracks = (flow: FlowLayout, node: DocumentElement, axis: Axis, extent: Dimension | undefined): readonly GridTrack[] => {
  const property = axis === "column" ? "grid-auto-columns" : "grid-auto-rows"
  const chosen = flow.styles.styles(node).read(property, ["grid"], (tokens, declaration) => {
    if (declaration.property === property) {
      const type = cssWide(tokens)
      if (type === "initial" || type === "unset" || type === "revert") return unset
      if (type !== undefined) return unknown(`CSS '${property}: ${type}' needs the parent grid cascade.`)
      return valueOf(tokens)
    }
    return templateWords(tokens) === undefined ? unknown(`Grid shorthand '${cssText(tokens)}' needs auto-track lowering.`) : unset
  })
  const tokens = flow.styles.get(node, chosen, undefined)
  return tokens === undefined ? [autoTrack] : readTrackList(flow, node, tokens, extent).tracks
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
