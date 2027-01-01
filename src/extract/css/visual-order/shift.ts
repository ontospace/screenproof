import { lConst, lVar, linearConstraint, normalizeExactExpr, type LinearConstraint, type LinearObligation } from "../../../check/layout/constraints"
import type { LinearWitness } from "../../../check/layout/linear-proof"
import { compareRat, parseRat, subRat, type Rational } from "../../../check/layout/rational"
import type { DocumentElement } from "../document"
import type { Rect } from "../reflow/box-model"
import type { LayoutBox } from "../reflow/flow"
import { minus, plus, scale, zero, type Dimension } from "../reflow/geometry"
import { cssText } from "../syntax"
import { edgeX, edgeY, exactPoint, mappedRect, type Worlds } from "./decision"
import type { Trace } from "./trace"

export const movementThreshold = 3
// Browser layout resolves used coordinates to a subpixel grid. Keep near-
// threshold pairs out of the zero-shift proof unless exact movement clears it.
const coordinateSlack = 1 / 32

interface ShiftSubject {
  readonly key: string
  readonly node: DocumentElement
  readonly owner: LayoutBox
  readonly fragment?: string
  readonly rect: Rect
}

const neutralPaint = ["none", "normal", "transparent", "initial", "unset", "revert"]
const nonzero = (expr: Dimension): boolean => {
  const normalized = normalizeExactExpr(expr)
  return normalized.coeffs.size > 0 || normalized.constant[0] !== 0n
}

const hasBoxEffects = (trace: Trace, owner: LayoutBox): boolean => {
  const { node, style } = owner
  if (style.overflowX !== "visible" || style.overflowY !== "visible" || Object.values(style.border).some(nonzero)) return true
  for (const [property, alias] of [
    ["background-color", ["background"]],
    ["background-image", ["background"]],
    ["box-shadow", []],
    ["outline-style", ["outline"]],
  ] as const) {
    const raw = trace.styles.slot(node, property, alias)
    if (raw !== undefined && !neutralPaint.includes(cssText(raw).toLowerCase())) return true
  }
  return false
}

/** Keep text by source owner and fragment ordinal, so words wrapping into a
 * different line are paired with their own previous layout positions. */
export const shiftSubjects = (trace: Trace): readonly ShiftSubject[] => {
  const placements: ShiftSubject[] = []
  const boxes = trace.scene?.boxes ?? []
  const text = trace.scene?.text ?? []
  const native = new Set(["button", "input", "textarea", "select", "img", "video", "canvas", "meter", "progress", "hr"])
  const parents = new Set(boxes.flatMap(({ parent }) => (parent === undefined ? [] : [parent])))
  const ink = new Set(text.map(({ box }) => box))
  for (const box of boxes) {
    const { node, style } = box
    if (node === trace.document.root || style.position === "sticky" || !trace.styles.text(node).visibility) continue
    if (native.has(node.tag) || parents.has(box) || ink.has(box) || hasBoxEffects(trace, box)) placements.push({ key: `box_${node.order}`, node, owner: box, rect: box.outer })
  }
  const ordinals = new Map<number, number>()
  for (const part of text) {
    if (part.value.trim() === "" || !trace.styles.text(part.node).visibility) continue
    const ordinal = ordinals.get(part.node.order) ?? 0
    ordinals.set(part.node.order, ordinal + 1)
    placements.push({ key: `text_${part.node.order}_${ordinal}`, node: part.node, owner: part.box, rect: part.rect, fragment: part.value })
  }
  return placements
}

interface AxisBounds {
  readonly from: Dimension
  readonly to: Dimension
}

const positionBounds = (box: Rect, axis: "x" | "y"): AxisBounds => (axis === "x" ? { from: box.x, to: edgeX(box) } : { from: box.y, to: edgeY(box) })

const clipBounds = (subject: ShiftSubject, rect: Rect, axis: "x" | "y", rename: (dimension: Dimension) => Dimension): readonly AxisBounds[] => {
  const bounds = [positionBounds(rect, axis), { from: zero, to: lVar(axis === "x" ? "vw" : "vh") }]
  for (let ancestor: LayoutBox | undefined = subject.owner; ancestor !== undefined; ancestor = ancestor.viewportFixed ? undefined : ancestor.parent) {
    if (ancestor === subject.owner && subject.fragment === undefined) continue
    const overflow = axis === "x" ? ancestor.style.overflowX : ancestor.style.overflowY
    if (overflow !== "visible") {
      const side = positionBounds(mappedRect(ancestor.padding, rename), axis)
      const margin = overflow === "clip" ? rename(ancestor.style.clipMargin) : zero
      bounds.push({ from: minus(side.from, margin), to: plus(side.to, margin) })
    }
    if (axis === "y" && ancestor.clampBottom !== undefined) bounds.push({ from: bounds[0]!.from, to: rename(ancestor.clampBottom) })
  }
  return bounds
}

const invisible = (prefix: string, clip: readonly (readonly AxisBounds[])[]): readonly LinearConstraint[] =>
  clip.flatMap((bounds, axis) => bounds.flatMap((a, i) => bounds.map((b, j) => linearConstraint(`${prefix}_${axis}_${i}_${j}`, a.from, ">=", b.to))))

export interface CheckedShift {
  readonly id: string
  readonly site: DocumentElement
  readonly first: Rect
  readonly second: Rect
  readonly obligations: readonly LinearObligation[]
  readonly exactObligations: readonly LinearObligation[]
  readonly oldClip: readonly (readonly AxisBounds[])[]
  readonly newClip: readonly (readonly AxisBounds[])[]
  readonly inlineStarts: readonly [Dimension, Dimension]
  readonly blockStarts: readonly [Dimension, Dimension]
}

const witnessValue = (expr: Dimension, witness: LinearWitness): Rational => parseRat(exactPoint(expr, witness))!

const visiblyPainted = (clip: readonly (readonly AxisBounds[])[], witness: LinearWitness): boolean =>
  clip.every((bounds) => bounds.every((a) => bounds.every((b) => compareRat(subRat(witnessValue(b.to, witness), witnessValue(a.from, witness)), [1n, 1n]) >= 0)))

const materialMovement = (coordinates: readonly [Dimension, Dimension], witness: LinearWitness): boolean => {
  const [old, current] = coordinates.map((coord) => witnessValue(coord, witness)) as [Rational, Rational]
  const [magnitude, denominator] = subRat(current, old)
  const distance: Rational = [magnitude < 0n ? -magnitude : magnitude, denominator]
  const threshold: Rational = old[1] === 1n && current[1] === 1n ? [3n, 1n] : [97n, 32n]
  return compareRat(distance, threshold) >= 0
}

/** A concrete refutation needs a pixel-sized visible region and movement that
 * survives coordinate snapping. Near-threshold cases still block a claim. */
export const visibleShiftWitness = (subject: CheckedShift, witness: LinearWitness): boolean => {
  const old = visiblyPainted(subject.oldClip, witness)
  const current = visiblyPainted(subject.newClip, witness)
  return (old && current && materialMovement(subject.inlineStarts, witness)) || ((old || current) && materialMovement(subject.blockStarts, witness))
}

export interface ShiftModel {
  readonly checks: readonly CheckedShift[]
  readonly issues: readonly { readonly node: DocumentElement; readonly reason: string }[]
}

export const shifts = (before: readonly ShiftSubject[], after: readonly ShiftSubject[], firstTrace: Trace, secondTrace: Trace, worlds: Worlds): ShiftModel => {
  const remaining = new Map(after.map((item) => [item.key, item]))
  const checks: CheckedShift[] = []
  const issues: ShiftModel["issues"][number][] = []
  for (const old of before) {
    const current = remaining.get(old.key)
    remaining.delete(old.key)
    if (current === undefined || old.fragment !== current.fragment) {
      if (old.fragment !== undefined)
        issues.push({ node: old.node, reason: "Media settlement changed text fragment identities. Shaped text ranges need a separate before/after match." })
      continue
    }
    const first = mappedRect(old.rect, worlds.first)
    const second = mappedRect(current.rect, worlds.second)
    const prefix = old.key
    const rtlBefore = firstTrace.styles.text(old.node).direction === "rtl"
    const rtlAfter = secondTrace.styles.text(current.node).direction === "rtl"
    const inlineStarts = [rtlBefore ? edgeX(first) : first.x, rtlAfter ? edgeX(second) : second.x] as const
    const blockStarts = [first.y, second.y] as const
    const inline = minus(inlineStarts[1], inlineStarts[0])
    const block = minus(blockStarts[1], blockStarts[0])
    const empty = [first, second].flatMap((rect, index) =>
      ["width", "height"].map((size) => linearConstraint(`${prefix}_empty_${index}_${size}`, rect[size as "width" | "height"], "<=", zero))
    )
    // Chromium projects both frame rectangles into the post-layout clip.
    const oldClip = ["x", "y"].map((axis) => clipBounds(current, first, axis as "x" | "y", worlds.second))
    const newClip = ["x", "y"].map((axis) => clipBounds(current, second, axis as "x" | "y", worlds.second))
    const oldClipped = invisible(`${prefix}_old_clip`, oldClip)
    const newClipped = invisible(`${prefix}_new_clip`, newClip)
    const clauses = (threshold: number): readonly LinearObligation[] => {
      const subject = (axis: string, value: Dimension, direction: number, unreachable: readonly LinearConstraint[]): LinearObligation => ({
        kind: "or",
        id: `${prefix}_${axis}_${direction === 1 ? "positive" : "negative"}`,
        clauses: [linearConstraint(`${prefix}_within_threshold`, scale(direction, value), "<", lConst(threshold)), ...empty, ...unreachable],
      })
      return [1, -1].flatMap((direction) => [
        subject("inline", inline, direction, [...oldClipped, ...newClipped]),
        subject("old_visible_block", block, direction, oldClipped),
        subject("new_visible_block", block, direction, newClipped),
      ])
    }
    checks.push({
      id: prefix,
      site: old.node,
      first,
      second,
      obligations: clauses(movementThreshold - coordinateSlack),
      exactObligations: clauses(movementThreshold),
      oldClip,
      newClip,
      inlineStarts,
      blockStarts,
    })
  }
  for (const item of remaining.values())
    if (item.fragment !== undefined) issues.push({ node: item.node, reason: "Media settlement generated a text fragment without a matching prior text range." })
  return { checks, issues }
}
