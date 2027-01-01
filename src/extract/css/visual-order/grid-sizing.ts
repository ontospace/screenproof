import type { BoxStyle } from "../reflow/box-model"
import type { FlowLayout } from "../reflow/flow"
import { LayoutUnsupported, minus, plus, scale, sum, zero, type Dimension } from "../reflow/geometry"
import type { PlacedGridItem } from "./grid-placement"
import { autoTrack, type Axis, type GridRange, type GridTrack, type TrackBreadth } from "./grid-values"

export interface Contribution {
  readonly member: PlacedGridItem
  readonly min: Dimension
  readonly max: Dimension
}
interface AxisTracks {
  readonly start: number
  readonly sizes: readonly Dimension[]
  readonly starts: readonly Dimension[]
  readonly gaps: readonly Dimension[]
  readonly total: Dimension
}
export type Align = "normal" | "stretch" | "start" | "end" | "self-start" | "self-end" | "center" | "left" | "right" | "space-between" | "space-around" | "space-evenly" | "auto"
export interface Alignment {
  readonly value: Align
  readonly safe: boolean
}

export const getRange = (grid: AxisTracks, range: GridRange): { start: Dimension; size: Dimension } => {
  const index = range.start - grid.start
  const size = plus(sum(grid.sizes.slice(index, index + range.span)), sum(grid.gaps.slice(index, index + range.span - 1)))
  return { start: grid.starts[index]!, size }
}

export const implicitTracks = (
  axis: Axis,
  range: GridRange,
  explicit: readonly GridTrack[],
  implicit: readonly GridTrack[],
  items: readonly PlacedGridItem[]
): readonly GridTrack[] =>
  Array.from({ length: range.span }, (_, i) => {
    const track = i + range.start
    const rotation = track >= 0 ? track - explicit.length : track
    const entry = explicit[track] ?? implicit[((rotation % implicit.length) + implicit.length) % implicit.length] ?? autoTrack
    if (entry.autoFit !== true || items.some((item) => item[axis].start <= track && track < item[axis].start + item[axis].span)) return entry
    const fixed = { kind: "fixed", value: zero } as const
    return { min: fixed, max: fixed, collapsed: true }
  })

const fillLimits = (flow: FlowLayout, bases: readonly Dimension[], limits: readonly Dimension[], initial: Dimension): readonly Dimension[] => {
  const sizes = [...bases]
  const active = new Set(bases.flatMap((base, i) => (flow.g.lessThan(base, limits[i]!) ? [i] : [])))
  let remaining = initial
  while (active.size > 0 && flow.g.lessThan(zero, remaining)) {
    const equal = flow.g.fraction(remaining, 1, active.size, "grid_growth")
    const capped = [...active].filter((index) => flow.g.atMost(minus(limits[index]!, sizes[index]!), equal))
    if (capped.length === 0) {
      for (const index of active) sizes[index] = plus(sizes[index]!, equal)
      break
    }
    for (const index of capped) {
      remaining = minus(remaining, minus(limits[index]!, sizes[index]!))
      sizes[index] = limits[index]!
      active.delete(index)
    }
  }
  return sizes
}

const effectiveBreadth = (type: TrackBreadth, min: Dimension, max: Dimension, maximum: boolean): Dimension => {
  if (type.kind === "fixed") return type.value
  if (type.kind === "min-content") return min
  if (type.kind === "max-content" || (type.kind === "auto" && maximum)) return max
  return min
}

const intrinsicContributions = (flow: FlowLayout, index: GridRange, axis: Axis, tracks: readonly GridTrack[], items: readonly Contribution[], gap: Dimension) => {
  const min = tracks.map(() => zero)
  const max = tracks.map(() => zero)
  for (const { member, min: small, max: large } of items) {
    const range = member[axis]
    if (range.span !== 1) continue
    const i = range.start - index.start
    min[i] = flow.g.max(min[i]!, small)
    max[i] = flow.g.max(max[i]!, large)
  }
  for (const { member, min: small, max: large } of items) {
    const range = member[axis]
    if (range.span === 1) continue
    const start = range.start - index.start
    const covered = tracks.slice(start, start + range.span)
    if (covered.every(({ min, max }) => min.kind === "fixed" && max.kind === "fixed")) continue
    const adjustable = covered.flatMap(({ min, max }, i) => (min.kind === "auto" && max.kind === "auto" ? [i + start] : []))
    if (adjustable.length !== 1 || covered.some(({ max }) => max.kind === "flex"))
      throw new LayoutUnsupported(member.node, "A spanning grid item needs intrinsic deficit distribution across variable tracks.")
    const slot = adjustable[0]!
    const occupied = (values: readonly Dimension[], maximum: boolean): Dimension =>
      plus(
        scale(range.span - 1, gap),
        sum(
          covered.flatMap((track, offset) => {
            const i = start + offset
            return i === slot ? [] : [effectiveBreadth(maximum ? track.max : track.min, values[i]!, values[i]!, maximum)]
          })
        )
      )
    min[slot] = flow.g.max(min[slot]!, minus(small, occupied(min, false)))
    max[slot] = flow.g.max(max[slot]!, minus(large, occupied(max, true)))
  }
  return { min, max }
}

const flexibleTracks = (
  flow: FlowLayout,
  tracks: readonly GridTrack[],
  intrinsic: readonly Dimension[],
  bases: readonly Dimension[],
  space: Dimension | undefined
): readonly Dimension[] => {
  const flex = new Map(tracks.flatMap(({ max }, i) => (max.kind === "flex" && max.weight > 0 ? [[i, max.weight] as const] : [])))
  if (flex.size === 0) return bases
  const sizes = [...bases]
  if (space === undefined) {
    let fraction = zero
    for (const [i, weight] of flex) fraction = flow.g.max(fraction, flow.g.fraction(flow.g.max(bases[i]!, intrinsic[i]!), 1, Math.max(1, weight), "grid_intrinsic_fraction"))
    for (const [i, weight] of flex) sizes[i] = flow.g.max(sizes[i]!, scale(weight, fraction))
    return sizes
  }
  let free = minus(space, sum(bases.filter((_, i) => !flex.has(i))))
  while (flex.size > 0) {
    const total = Math.max(
      1,
      [...flex.values()].reduce((size, weight) => size + weight, 0)
    )
    const part = (weight: number): Dimension => flow.g.fraction(free, weight, total, "grid_fraction")
    const frozen = [...flex].filter(([index, weight]) => flow.g.lessThan(part(weight), bases[index]!))
    if (frozen.length === 0) {
      for (const [index, weight] of flex) sizes[index] = part(weight)
      break
    }
    for (const [index] of frozen) {
      free = minus(free, bases[index]!)
      flex.delete(index)
    }
  }
  return sizes
}

export const alignOffset = (flow: FlowLayout, alignment: Alignment, room: Dimension, dir: BoxStyle["direction"], count: number): { start: Dimension; between: Dimension } => {
  const start = { start: zero, between: zero }
  switch (alignment.value) {
    case "left":
      return dir === "rtl" ? { ...start, start: room } : start
    case "right":
      return dir === "ltr" ? { ...start, start: room } : start
    case "end":
    case "self-end":
      return { ...start, start: alignment.safe ? flow.g.max(zero, room) : room }
    case "center":
      return { ...start, start: scale(0.5, alignment.safe ? flow.g.max(zero, room) : room) }
    case "space-between":
      return count < 2 ? start : { ...start, between: flow.g.fraction(flow.g.max(zero, room), 1, count - 1, "grid_between") }
    case "space-evenly":
    case "space-around": {
      if (count === 0) return start
      if (flow.g.lessThan(room, zero)) return { ...start, start: scale(0.5, room) }
      const between = flow.g.fraction(room, 1, count + Number(alignment.value === "space-evenly"), "grid_between")
      return { start: alignment.value === "space-evenly" ? between : scale(0.5, between), between }
    }
    default:
      return start
  }
}

export const dimensionTracks = (
  flow: FlowLayout,
  parent: BoxStyle,
  axis: Axis,
  extent: Dimension | undefined,
  gap: Dimension,
  range: GridRange,
  tracks: readonly GridTrack[],
  contributions: readonly Contribution[],
  distribution: Alignment
): AxisTracks => {
  const { min, max } = intrinsicContributions(flow, range, axis, tracks, contributions, gap)
  const bases = tracks.map(({ min: type }, index) => effectiveBreadth(type, min[index]!, max[index]!, false))
  const limits = tracks.map(({ max: type }, index) => (type.kind === "flex" ? bases[index]! : flow.g.max(bases[index]!, effectiveBreadth(type, min[index]!, max[index]!, true))))
  const finalActive = tracks.findLastIndex(({ collapsed }) => collapsed !== true)
  const separates = tracks.map(({ collapsed }, index) => collapsed !== true && index < finalActive)
  const actualGaps = separates.map((active) => (active ? gap : zero))
  const gaps = sum(actualGaps)
  const width = extent === undefined ? undefined : minus(extent, gaps)
  const nonflex = width === undefined ? limits : fillLimits(flow, bases, limits, minus(width, sum(bases)))
  let sizes = flexibleTracks(flow, tracks, max, nonflex, width)
  let room = extent === undefined ? zero : minus(extent, plus(sum(sizes), gaps))
  if ((distribution.value === "normal" || distribution.value === "stretch") && extent !== undefined) {
    const count = tracks.filter(({ max }) => max.kind === "auto").length
    if (count > 0) {
      const per = flow.g.fraction(flow.g.max(zero, room), 1, count, "grid_stretch")
      sizes = sizes.map((size, index) => (tracks[index]?.max.kind === "auto" ? plus(size, per) : size))
      room = minus(extent, plus(sum(sizes), gaps))
    }
  }
  const { start, between } = alignOffset(flow, distribution, room, axis === "column" ? parent.direction : "ltr", tracks.filter(({ collapsed }) => collapsed !== true).length)
  const steps = actualGaps.map((base, i) => (separates[i] ? plus(between, base) : zero))
  let cursor = start
  const starts = sizes.map((size, index) => {
    const at = cursor
    cursor = plus(cursor, plus(size, steps[index]!))
    return at
  })
  return { start: range.start, sizes, starts, gaps: steps, total: plus(sum(sizes), gaps) }
}
