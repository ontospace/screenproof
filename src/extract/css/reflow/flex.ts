import { normalizeExactExpr } from "../../../check/layout/constraints"
import { addRat, compareRat, decimalRational, divRat, mulRat, ONE, ZERO, type Rational } from "../../../check/layout/rational"
import { cssWide, unknown, unset, valueOf, type Reading } from "../cascade"
import type { DocumentElement } from "../document"
import { cssLength } from "../lengths"
import { cssExactNumber } from "../scalar"
import { cssText, cssWords, isIdent, type CssToken } from "../syntax"
import { blockEdges, constrainedSize, contentSize, decorationHeight, decorationWidth, inlineEdges, type BoxInput, type BoxStyle } from "./box-model"
import type { ContentFlow, FlowLayout, LocalBox, PositionedBox } from "./flow"
import { LayoutUnsupported, minus, plus, scale, sum, zero, type Dimension } from "./geometry"

type Axis = "width" | "height"
type Direction = "row" | "row-reverse" | "column" | "column-reverse"
type Wrap = "nowrap" | "wrap" | "wrap-reverse"
type Align = "normal" | "stretch" | "start" | "end" | "flex-start" | "flex-end" | "center"
type Distribution = Align | "space-between" | "space-around" | "space-evenly"

interface Item {
  readonly node: DocumentElement
  readonly style: BoxStyle
  readonly base: Dimension
  readonly hypo: Dimension
  readonly outer: Dimension
  readonly grow: number
  readonly shrink: number
  readonly minAuto: Dimension
  readonly order: number
  readonly before: Dimension | undefined
  readonly after: Dimension | undefined
}
const widths = (item: Item, size: Dimension): Dimension => plus(size, item.outer)
const alignment = ["normal", "stretch", "start", "end", "flex-start", "flex-end", "center"] as const
const distributed = [...alignment, "space-between", "space-around", "space-evenly"] as const

const readPart = <T>(
  flow: FlowLayout,
  node: DocumentElement,
  property: string,
  fallback: T,
  read: (part: readonly CssToken[]) => Reading<T>,
  fallbackFromShorthand: (parts: readonly (readonly CssToken[])[]) => readonly CssToken[] | undefined,
  shorthand = "flex"
): T =>
  flow.styles.get(
    node,
    flow.styles.styles(node).read(property, [shorthand], (tokens, declaration) => {
      const normal = cssWide(tokens)
      if (normal === "initial" || normal === "unset") return unset
      if (normal !== undefined) return unknown(`'${property}: ${normal}' needs inherited or origin-specific flex styles.`)
      if (declaration.property !== shorthand) return read(tokens)
      const part = fallbackFromShorthand(cssWords(tokens))
      return part === undefined ? valueOf(fallback) : read(part)
    }),
    fallback
  )

const numeric = (part: readonly CssToken[]): number | undefined => (part.length === 1 && part[0]?.kind === "number" ? cssExactNumber(part[0].value, 0, 1e6) : undefined)

const flexShorthand = (parts: readonly (readonly CssToken[])[]): readonly [number, number, readonly CssToken[] | undefined] | undefined => {
  if (parts.length === 0 || parts.length > 3) return undefined
  const first = parts[0]!
  if (first.length === 1 && parts.length === 1) {
    if (isIdent(first[0], "none")) return [0, 0, undefined]
    if (isIdent(first[0], "auto")) return [1, 1, undefined]
  }
  const factors: number[] = []
  let basis: readonly CssToken[] | undefined
  for (const part of parts) {
    const value = numeric(part)
    if (value !== undefined && factors.length < 2) {
      if (value < 0) return undefined
      factors.push(value)
    } else if (basis === undefined && (value === undefined || value === 0)) basis = part
    else return undefined
  }
  const percentage: readonly CssToken[] = [
    { kind: "number", value: "0", text: "0", line: first[0]?.line ?? 1 },
    { kind: "symbol", value: "%", text: "%", line: first[0]?.line ?? 1 },
  ]
  return [factors[0] ?? 1, factors[1] ?? 1, basis ?? percentage]
}

const flexFactor = (flow: FlowLayout, node: DocumentElement, factor: "grow" | "shrink"): number => {
  const index = factor === "grow" ? 0 : 1
  return readPart(
    flow,
    node,
    `flex-${factor}`,
    index,
    (part) => {
      const value = numeric(part)
      return value === undefined || value < 0 ? unknown("A flex factor must be a finite nonnegative scalar.") : valueOf(value)
    },
    (parts) => {
      const resolved = flexShorthand(parts)
      if (resolved === undefined) throw new LayoutUnsupported(node, "The flex shorthand needs supported basis and factor values.")
      const factor = String(resolved[index])
      return [{ kind: "number", text: factor, value: factor, line: node.line }]
    }
  )
}

const flexBasis = (flow: FlowLayout, node: DocumentElement, main: Dimension | undefined): Dimension | "auto" | "content" =>
  readPart<Dimension | "auto" | "content">(
    flow,
    node,
    "flex-basis",
    "auto",
    (tokens) => {
      if (tokens.length === 1 && isIdent(tokens[0], "content")) return valueOf("content")
      if (main === undefined && tokens.some((token) => token.kind === "symbol" && token.value === "%")) return valueOf("content")
      const value = cssLength(tokens, "vw", main !== undefined, true, flow.styles.refs(node, main))
      if (value.kind !== "value") return value
      return valueOf(value.value === "auto" ? "auto" : flow.g.resolve(value.value))
    },
    (parts) => {
      const resolved = flexShorthand(parts)
      if (resolved === undefined) throw new LayoutUnsupported(node, "The flex shorthand needs supported basis and factor values.")
      return resolved[2]
    }
  )

const directionOf = (flow: FlowLayout, node: DocumentElement): Direction => {
  const allowed = ["row", "row-reverse", "column", "column-reverse"] as const
  return readPart<Direction>(
    flow,
    node,
    "flex-direction",
    "row",
    (tokens) => {
      const mode = cssText(tokens) as Direction
      return allowed.includes(mode) ? valueOf(mode) : unknown(`Flex direction '${mode}' is unresolved.`)
    },
    (parts) => parts.find((part) => allowed.includes(cssText(part) as Direction)),
    "flex-flow"
  )
}

const wrapOf = (flow: FlowLayout, node: DocumentElement): Wrap => {
  const allowed = ["nowrap", "wrap", "wrap-reverse"] as const
  return readPart<Wrap>(
    flow,
    node,
    "flex-wrap",
    "nowrap",
    (tokens) => {
      const mode = cssText(tokens) as Wrap
      return allowed.includes(mode) ? valueOf(mode) : unknown(`Flex wrapping '${mode}' is unresolved.`)
    },
    (parts) => parts.find((part) => allowed.includes(cssText(part) as Wrap)),
    "flex-flow"
  )
}

const gapAt = (flow: FlowLayout, node: DocumentElement, axis: "row" | "column", basis?: Dimension): Dimension => {
  const property = `${axis}-gap`
  return flow.styles.get(
    node,
    flow.styles.styles(node).read(property, ["gap"], (tokens, declaration) => {
      if (["normal", "initial", "unset"].includes(cssText(tokens))) return unset
      const parts = cssWords(tokens)
      const part = declaration.property === "gap" && axis === "column" ? (parts[1] ?? parts[0]) : parts[0]
      if (part === undefined || parts.length > (declaration.property === "gap" ? 2 : 1)) return unknown("The flex gap value is unresolved.")
      if (basis === undefined && part.some((token) => token.kind === "symbol" && token.value === "%")) return valueOf(zero)
      const measured = cssLength(part, "vw", basis !== undefined, true, flow.styles.refs(node, basis))
      if (measured.kind !== "value" || measured.value === "auto") return unknown("The flex gap needs a supported nonnegative length.")
      return valueOf(flow.g.resolve(measured.value))
    }),
    zero
  )
}

const usedSize = (flow: FlowLayout, item: Item, content: Dimension, axis: Axis): Dimension =>
  flow.g.max(item.minAuto, constrainedSize(flow.styles, item.style, flow.g.max(zero, content), axis))

const exactRatio = (flow: FlowLayout, node: DocumentElement, amount: Dimension, [n, d]: Rational): Dimension => {
  const num = Number(n)
  const den = Number(d)
  if (!Number.isFinite(num) || !Number.isFinite(den) || compareRat(decimalRational(num), [n, 1n]) !== 0 || compareRat(decimalRational(den), [d, 1n]) !== 0)
    throw new LayoutUnsupported(node, "The flex allocation ratio exceeds exact CSS scalar representation.")
  return flow.g.fraction(amount, num, den, `flex_${node.order}`)
}

const allocate = (flow: FlowLayout, owner: DocumentElement, items: readonly Item[], main: Dimension | undefined, gap: Dimension, axis: Axis): readonly Dimension[] => {
  if (main === undefined) return items.map((item) => item.hypo)
  const g = flow.g
  const gaps = scale(Math.max(0, items.length - 1), gap)
  const space = minus(main, gaps)
  const grow = g.lessThan(sum(items.map((item) => widths(item, item.hypo))), space)
  const factor = (item: Item): number => (grow ? item.grow : item.shrink)
  const frozen = new Map<Item, Dimension>()
  for (const item of items) {
    if (factor(item) === 0 || (grow ? g.lessThan(item.hypo, item.base) : g.lessThan(item.base, item.hypo))) frozen.set(item, item.hypo)
  }
  const freeSpace = (): Dimension => minus(space, sum(items.map((item) => widths(item, frozen.get(item) ?? item.base))))
  const initial = freeSpace()
  for (let pass = 0; pass < items.length; pass += 1) {
    const remaining = items.filter((item) => !frozen.has(item))
    if (remaining.length === 0) break
    const factors = remaining.reduce((total, item) => addRat(total, decimalRational(factor(item))), ZERO)
    let free = freeSpace()
    if (compareRat(factors, ONE) < 0) {
      const limit = exactRatio(flow, owner, initial, factors)
      free = grow ? g.min(limit, free) : g.max(limit, free)
    }
    const weights = grow ? remaining.map((item) => decimalRational(factor(item))) : shrinkWeights(owner, remaining)
    const total = weights.reduce(addRat, ZERO)
    const proposed = remaining.map((item, index) => {
      const weight = weights[index]!
      const adjustment = total[0] === 0n || weight[0] === 0n ? zero : exactRatio(flow, item.node, free, divRat(weight, total))
      const target = plus(item.base, adjustment)
      return { item, target, clamped: usedSize(flow, item, target, axis) }
    })
    const violation = sum(proposed.map(({ target, clamped }) => minus(clamped, target)))
    const negative = g.lessThan(violation, zero)
    const positive = !negative && g.lessThan(zero, violation)
    for (const row of proposed) {
      if ((!negative && !positive) || (negative ? g.lessThan(row.clamped, row.target) : g.lessThan(row.target, row.clamped))) frozen.set(row.item, row.clamped)
    }
  }
  if (frozen.size !== items.length) throw new LayoutUnsupported(owner, "Flex size freezing did not converge within the item count.")
  return items.map((item) => frozen.get(item)!)
}

const shrinkWeights = (owner: DocumentElement, items: readonly Item[]): readonly Rational[] => {
  if (items.length === 1) return [ONE]
  const forms = items.map((item) => normalizeExactExpr(item.base))
  const first = forms[0]!
  const equal = forms.every(
    (form) =>
      form.constant[0] === first.constant[0] &&
      form.constant[1] === first.constant[1] &&
      form.coeffs.size === first.coeffs.size &&
      [...form.coeffs].every(([id, value]) => value[0] === first.coeffs.get(id)?.[0] && value[1] === first.coeffs.get(id)?.[1])
  )
  if (equal) return items.map((item) => decimalRational(item.shrink))
  if (forms.some((item) => item.coeffs.size !== 0)) throw new LayoutUnsupported(owner, "Different viewport-dependent flex bases require nonlinear shrink ratios.")
  return forms.map((form, index) => mulRat(form.constant, decimalRational(items[index]!.shrink)))
}

const distribution = (flow: FlowLayout, align: Distribution, room: Dimension, count: number, reverse: boolean): { readonly start: Dimension; readonly between: Dimension } => {
  if (align === "center") return { start: scale(0.5, room), between: zero }
  if (align === "flex-end" || (align === "end" && !reverse) || (align === "start" && reverse)) return { start: room, between: zero }
  if (align === "space-between" || align === "space-around" || align === "space-evenly") {
    if (flow.g.lessThan(room, zero)) return { start: align === "space-between" ? zero : scale(0.5, room), between: zero }
    if (align === "space-between") return { start: zero, between: count < 2 ? zero : flow.g.fraction(room, 1, count - 1, "distribution") }
    const between = flow.g.fraction(room, 1, count + (align === "space-evenly" ? 1 : 0), "distribution")
    return { start: align === "space-around" ? scale(0.5, between) : between, between }
  }
  return { start: zero, between: zero }
}

export const flexFlow = (flow: FlowLayout, parent: BoxStyle, available: BoxInput): ContentFlow => {
  const node = parent.node
  const direction = directionOf(flow, node)
  const wrap = wrapOf(flow, node)
  const row = direction.startsWith("row")
  const reverseMain = row ? (parent.direction === "rtl") !== direction.endsWith("reverse") : direction.endsWith("reverse")
  const reverseCross = (wrap === "wrap-reverse") !== (!row && parent.direction === "rtl")
  const axis = row ? "width" : "height"
  const main = row ? available.width : available.height
  const cross = row ? available.height : available.width
  const mainGap = gapAt(flow, node, row ? "column" : "row", main)
  const crossGap = gapAt(flow, node, row ? "row" : "column", cross)
  const alignItems = flow.styles.word(node, "align-items", "stretch", alignment)
  const justify = flow.styles.word(node, "justify-content", "normal", distributed)
  const alignContent = flow.styles.word(node, "align-content", "stretch", distributed)
  const items = flow
    .flexItems(node)
    .map((child): Item => {
      const style = flow.nodeStyle(child, available)
      if (style.position === "fixed" || style.position === "absolute") throw new LayoutUnsupported(child, "Out-of-flow flex children need their resolved static position.")
      const nominal = flexBasis(flow, child, main)
      const explicit = row ? style.declaredWidth : style.declaredHeight
      const minProvided = row ? style.minWidth : style.minHeight
      const mainOverflow = row ? style.overflowX : style.overflowY
      const contentMinimum = minProvided === undefined && (mainOverflow === "visible" || mainOverflow === "clip")
      const intrinsic = row && (contentMinimum || nominal === "content" || (explicit === undefined && nominal === "auto")) ? flow.intrinsic(child, available) : undefined
      const natural =
        nominal === "content" || (explicit === undefined && nominal === "auto")
          ? row
            ? intrinsic?.max
            : flow.box(child, available, { blockified: true }, style).content.height
          : undefined
      const base =
        nominal === "auto" || nominal === "content"
          ? (natural ?? (explicit === undefined ? zero : contentSize(flow.styles, style, explicit, axis)))
          : contentSize(flow.styles, style, nominal, axis)
      const max = row ? style.maxWidth : style.maxHeight
      const intrinsicMin = row ? intrinsic?.min : contentMinimum ? natural : undefined
      let minAuto = intrinsicMin ?? zero
      if (explicit !== undefined) minAuto = flow.g.min(minAuto, contentSize(flow.styles, style, explicit, axis))
      if (max !== undefined) minAuto = flow.g.min(minAuto, contentSize(flow.styles, style, max, axis))
      const hypo = flow.g.max(minAuto, constrainedSize(flow.styles, style, base, axis))
      const before = row ? style.margin[reverseMain ? "right" : "left"] : style.margin[reverseMain ? "bottom" : "top"]
      const after = row ? style.margin[reverseMain ? "left" : "right"] : style.margin[reverseMain ? "top" : "bottom"]
      const orderTokens = flow.styles.slot(child, "order")
      const order = orderTokens === undefined || ["initial", "unset"].includes(cssText(orderTokens)) ? 0 : numeric(orderTokens)
      if (order === undefined || !Number.isInteger(order)) throw new LayoutUnsupported(child, "Flex order needs a bounded integer.")
      return {
        node: child,
        style,
        base,
        hypo,
        minAuto,
        order,
        before,
        after,
        outer: sum([row ? decorationWidth(style) : decorationHeight(style), before ?? zero, after ?? zero]),
        grow: flexFactor(flow, child, "grow"),
        shrink: flexFactor(flow, child, "shrink"),
      }
    })
    .sort((a, b) => a.order - b.order || a.node.order - b.node.order)
  const lines: Item[][] = []
  let current: Item[] = []
  let used = zero
  for (const item of items) {
    const next = widths(item, item.hypo)
    if (wrap !== "nowrap" && main !== undefined && current.length > 0 && flow.g.lessThan(main, sum([used, mainGap, next]))) {
      lines.push(current)
      current = []
      used = zero
    }
    used = current.length === 0 ? next : sum([used, mainGap, next])
    current.push(item)
  }
  if (current.length > 0) lines.push(current)
  if (lines.length === 0) return { children: [], ink: [], height: zero, baseline: zero }
  const placeBox = (item: Item, mainSize: Dimension, crossSize?: Dimension): LocalBox =>
    flow.box(
      item.node,
      available,
      {
        blockified: true,
        ...(row ? { width: mainSize, ...(crossSize === undefined ? {} : { height: crossSize }) } : { height: mainSize, ...(crossSize === undefined ? {} : { width: crossSize }) }),
        ...(!row && crossSize === undefined && item.style.declaredWidth === undefined ? { inlineAtomic: true } : {}),
      },
      item.style
    )
  const data = lines.map((line) => {
    const allocated = allocate(flow, node, line, main, mainGap, axis)
    const entries = line.map((item, index) => ({ item, size: allocated[index]!, box: placeBox(item, allocated[index]!) }))
    const thickness = entries.reduce(
      (value, { item, box }) => flow.g.max(value, plus(row ? box.height : box.width, row ? blockEdges(item.style.margin) : inlineEdges(item.style.margin))),
      zero
    )
    return { entries, thickness }
  })
  const totalThickness = plus(sum(data.map(({ thickness }) => thickness)), scale(data.length - 1, crossGap))
  const crossRoom = cross === undefined ? zero : minus(cross, totalThickness)
  const stretch = cross !== undefined && alignContent === "stretch" && flow.g.lessThan(zero, crossRoom) ? flow.g.fraction(crossRoom, 1, data.length, "align_content") : zero
  const across = distribution(flow, alignContent, crossRoom, data.length, wrap === "wrap-reverse")
  let crossOffset = across.start
  let naturalMain = zero
  const children: PositionedBox[] = []
  for (const [line, { entries, thickness }] of data.entries()) {
    const flexLine = wrap === "nowrap" && cross !== undefined ? cross : plus(thickness, stretch)
    const occupied = plus(
      sum(entries.map(({ item, box }) => plus(row ? box.width : box.height, plus(item.before ?? zero, item.after ?? zero)))),
      scale(entries.length - 1, mainGap)
    )
    const mainSize = main ?? occupied
    naturalMain = flow.g.max(naturalMain, occupied)
    const room = minus(mainSize, occupied)
    const autoMargins = entries.reduce((total, { item }) => total + Number(item.before === undefined) + Number(item.after === undefined), 0)
    const distributesToMargin = autoMargins > 0 && flow.g.lessThan(zero, room)
    const autoShare = distributesToMargin ? flow.g.fraction(room, 1, autoMargins, "auto_margin") : zero
    const arrangement = distributesToMargin ? { start: zero, between: zero } : distribution(flow, justify, room, entries.length, direction.endsWith("reverse"))
    let offset = arrangement.start
    for (const { item, size, box: preliminary } of entries) {
      const near = row ? item.style.margin[reverseCross ? "bottom" : "top"] : item.style.margin[reverseCross ? "right" : "left"]
      const far = row ? item.style.margin[reverseCross ? "top" : "bottom"] : item.style.margin[reverseCross ? "left" : "right"]
      const edges = row ? decorationHeight(item.style) : decorationWidth(item.style)
      const align = flow.styles.word(item.node, "align-self", "auto", ["auto", ...alignment])
      const effective = align === "auto" ? alignItems : align
      const stretchItem =
        (effective === "stretch" || effective === "normal") && near !== undefined && far !== undefined && (row ? item.style.declaredHeight : item.style.declaredWidth) === undefined
      const box = stretchItem ? placeBox(item, size, flow.g.max(zero, minus(minus(flexLine, edges), plus(near, far)))) : preliminary
      const outerCross = row ? box.height : box.width
      const crossFree = minus(minus(flexLine, outerCross), plus(near ?? zero, far ?? zero))
      const aligned =
        near === undefined || far === undefined
          ? near === undefined && flow.g.lessThan(zero, crossFree)
            ? scale(far === undefined ? 0.5 : 1, crossFree)
            : zero
          : distribution(flow, effective, crossFree, 1, wrap === "wrap-reverse").start
      const localCross = sum([crossOffset, near ?? zero, aligned])
      const crossExtent = cross ?? totalThickness
      const crossPosition = reverseCross ? minus(minus(crossExtent, localCross), outerCross) : localCross
      const mainOffset = plus(offset, item.before ?? autoShare)
      const outerMain = row ? box.width : box.height
      const mainPosition = reverseMain ? minus(minus(mainSize, mainOffset), outerMain) : mainOffset
      const relative = flow.positioned(item.node, item.style.position, available)
      children.push({ box, x: plus(row ? mainPosition : crossPosition, relative.x), y: plus(row ? crossPosition : mainPosition, relative.y), line })
      offset = sum([mainOffset, outerMain, item.after ?? autoShare, mainGap, arrangement.between])
    }
    crossOffset = sum([crossOffset, flexLine, crossGap, across.between])
  }
  return {
    children,
    ink: [],
    height: row ? (cross ?? totalThickness) : (main ?? naturalMain),
    baseline: children[0] === undefined ? zero : plus(children[0].y, children[0].box.baseline),
  }
}
