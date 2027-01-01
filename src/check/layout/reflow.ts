import { lAdd, lConst, lMul, lSub, type LinearConstraint, type LinearExpr, type LinearVar } from "./constraints"
import { DEFAULT_LAYOUT_VIEWPORT, validateViewport, viewportVariables, type ViewportRange } from "./geometry"
import { atomGoal, checkHierarchy, finishLayoutProof, modelIssue, nonnegative, type LayoutCheckResult, type LayoutGoal } from "./proof-result"
import { validRectangle, type Rectangle } from "./rectangles"

/** Critical domain field checked for zero clipping across the declared viewport. */
export interface CriticalFieldSpec {
  readonly id: string
  readonly kind: "money" | "id" | "date"
  readonly minContentWidth: number
  readonly containerWidth: LinearExpr
  /** False declares that this container permits visible overflow. Other ancestors are outside this model. */
  readonly clipsOverflow?: boolean
}

export const checkCriticalFieldNonClipping = (
  fields: readonly CriticalFieldSpec[],
  viewport: ViewportRange = DEFAULT_LAYOUT_VIEWPORT,
  options: {
    readonly textExpansionFactor?: number
    readonly variables?: readonly LinearVar[]
    readonly extraConstraints?: readonly LinearConstraint[]
  } = {}
): LayoutCheckResult => {
  const ruleId = "screenproof/critical-field-clipped"
  const name = "critical_field_non_clipping"
  const expansion = options.textExpansionFactor ?? 0
  const { diagnostics } = checkHierarchy(fields, () => undefined, ruleId)
  diagnostics.push(...validateViewport(viewport, ruleId, name))
  if (!nonnegative(expansion)) diagnostics.push(modelIssue(ruleId, name, "Text expansion must be a finite nonnegative factor."))
  const goals: LayoutGoal[] = []
  for (const field of fields) {
    if (!nonnegative(field.minContentWidth)) {
      diagnostics.push(modelIssue(ruleId, field.id, "The minimum content width must be finite and nonnegative."))
      continue
    }
    if (!nonnegative(expansion)) continue
    const required = field.clipsOverflow === false ? lConst(0) : lMul(lAdd(lConst(1), lConst(expansion)), lConst(field.minContentWidth))
    goals.push(
      atomGoal(`${field.id}_no_clip`, field.containerWidth, ">=", required, {
        ruleId,
        location: field.id,
        message:
          field.clipsOverflow === false
            ? `Critical ${field.kind} field '${field.id}' has a negative container width.`
            : `Critical ${field.kind} field '${field.id}' may receive less than its content width of ${field.minContentWidth}px with expansion factor ${expansion}.`,
      })
    )
  }
  return finishLayoutProof({
    ruleId,
    name,
    variables: [...viewportVariables(viewport), ...(options.variables ?? [])],
    constraints: options.extraConstraints ?? [],
    goals,
    diagnostics,
    details: { fields, viewport, options },
  })
}

interface HorizontalBox {
  readonly x: number
  readonly width: number
}

export interface RtlMirrorPair {
  readonly id: string
  readonly ltr: HorizontalBox
  readonly rtl: HorizontalBox
  readonly symmetric?: boolean
}

const differenceGoals = (id: string, lhs: LinearExpr, rhs: LinearExpr, tolerance: LinearExpr, failure: LayoutGoal["failure"]): readonly LayoutGoal[] => [
  atomGoal(`${id}_upper`, lSub(lhs, rhs), "<=", tolerance, failure),
  atomGoal(`${id}_lower`, lSub(rhs, lhs), "<=", tolerance, failure),
]

/** Check reflected edges, preserved width, and containment for the declared concrete LTR/RTL boxes. */
export const checkRtlMirror = (pairs: readonly RtlMirrorPair[], viewportWidth: number, tolerancePx = 1): LayoutCheckResult => {
  const ruleId = "screenproof/rtl-mirror"
  const name = "rtl_mirror"
  const { diagnostics } = checkHierarchy(pairs, () => undefined, ruleId)
  if (!nonnegative(viewportWidth) || !nonnegative(tolerancePx)) {
    diagnostics.push(modelIssue(ruleId, name, "Viewport width and mirror tolerance must be finite and nonnegative."))
  }
  const goals: LayoutGoal[] = []
  const tolerance = lConst(tolerancePx)
  const viewport = lConst(viewportWidth)
  for (const pair of pairs) {
    const { id, ltr, rtl } = pair
    if (![ltr.x, rtl.x].every(Number.isFinite) || !nonnegative(ltr.width) || !nonnegative(rtl.width)) {
      diagnostics.push(modelIssue(ruleId, id, "Mirror boxes require finite positions and finite nonnegative widths."))
      continue
    }
    const leftLtr = lConst(ltr.x)
    const widthLtr = lConst(ltr.width)
    const leftRtl = lConst(rtl.x)
    const widthRtl = lConst(rtl.width)
    const rightLtr = lAdd(leftLtr, widthLtr)
    const rightRtl = lAdd(leftRtl, widthRtl)
    const bounds = [
      ["ltr", leftLtr, rightLtr],
      ["rtl", leftRtl, rightRtl],
    ] as const
    for (const [direction, left, right] of bounds) {
      const overflow = {
        ruleId: "screenproof/rtl-overflow",
        location: id,
        message: `Element '${id}' extends outside the declared ${direction.toUpperCase()} viewport, including the ${tolerancePx}px tolerance.`,
      }
      goals.push(
        atomGoal(`${id}_${direction}_left`, left, ">=", lSub(lConst(0), tolerance), overflow),
        atomGoal(`${id}_${direction}_right`, right, "<=", lAdd(viewport, tolerance), overflow)
      )
    }
    if (pair.symmetric === false) continue
    const geometry = `LTR x=${ltr.x}, width=${ltr.width}; RTL x=${rtl.x}, width=${rtl.width}; viewport width=${viewportWidth}`
    const mismatch = {
      ruleId: "screenproof/rtl-mirror-mismatch",
      location: id,
      message: `Element '${id}' does not preserve its reflected position and width within ${tolerancePx}px.`,
      counterexample: geometry,
    }
    goals.push(
      ...differenceGoals(`${id}_mirror_x`, leftRtl, lSub(viewport, rightLtr), tolerance, mismatch),
      ...differenceGoals(`${id}_mirror_right`, rightRtl, lSub(viewport, leftLtr), tolerance, mismatch),
      ...differenceGoals(`${id}_mirror_width`, widthRtl, widthLtr, tolerance, mismatch)
    )
  }
  return finishLayoutProof({ ruleId, name, goals, diagnostics, details: { viewportWidth, tolerancePx, pairs } })
}

/** Declared before/after geometry for one transition, for example skeleton to loaded. */
export interface ClsBoxPair {
  readonly id: string
  readonly before: Rectangle<number>
  readonly after: Rectangle<number>
  readonly isMedia?: boolean
}

/** Exact paired-box stability by default. Explicit tolerances bound deltas for this pair of states. */
export const checkClsZero = (pairs: readonly ClsBoxPair[], tolerancePx = 0, aspectTolerance = 0): LayoutCheckResult => {
  const ruleId = "screenproof/cls-zero"
  const name = "cls_zero"
  const { diagnostics } = checkHierarchy(pairs, () => undefined, ruleId)
  if (!nonnegative(tolerancePx) || !nonnegative(aspectTolerance)) {
    diagnostics.push(modelIssue(ruleId, name, "Geometry and aspect-ratio tolerances must be finite and nonnegative."))
  }
  const goals: LayoutGoal[] = []
  for (const { id, before, after, isMedia } of pairs) {
    if (!validRectangle(before) || !validRectangle(after)) {
      diagnostics.push(modelIssue(ruleId, id, "Before and after rectangles must have finite positions and finite nonnegative dimensions."))
      continue
    }
    const geometry = `before=(${before.x},${before.y},${before.width},${before.height}); after=(${after.x},${after.y},${after.width},${after.height})`
    const shift = {
      ruleId: "screenproof/cls-shift",
      location: id,
      message: `Paired state '${id}' has a geometry delta greater than ${tolerancePx}px.`,
      counterexample: geometry,
    }
    for (const dimension of ["x", "y", "width", "height"] as const) {
      goals.push(...differenceGoals(`${id}_${dimension}`, lConst(after[dimension]), lConst(before[dimension]), lConst(tolerancePx), shift))
    }
    if (isMedia !== true) continue
    if (before.width === 0 || before.height === 0 || after.width === 0 || after.height === 0) {
      diagnostics.push(modelIssue("screenproof/cls-aspect-ratio", id, "Positive media dimensions are required to establish an aspect ratio for both states."))
      continue
    }
    if (!nonnegative(aspectTolerance)) continue
    // With positive heights, cross multiplication preserves the order and avoids rounded division.
    const beforeRatio = lMul(lConst(before.width), lConst(after.height))
    const afterRatio = lMul(lConst(after.width), lConst(before.height))
    const tolerance = lMul(lMul(lConst(aspectTolerance), lConst(before.height)), lConst(after.height))
    goals.push(
      ...differenceGoals(`${id}_aspect`, afterRatio, beforeRatio, tolerance, {
        ruleId: "screenproof/cls-aspect-ratio",
        location: id,
        message: `Media '${id}' changes aspect ratio by more than the declared tolerance of ${aspectTolerance}.`,
        counterexample: geometry,
      })
    )
  }
  return finishLayoutProof({ ruleId, name, goals, diagnostics, details: { pairs, tolerancePx, aspectTolerance } })
}
