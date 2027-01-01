import { lConst, lSub, type LinearExpr, type LinearSpec } from "./constraints"
import { intervalClamp, intervalMul, nextDown, nextUp, pointInterval, type Interval } from "./interval"
import { atomGoal, checkHierarchy, finishLayoutProof, modelIssue, nonnegative, orGoal, type LayoutCheckResult, type LayoutGoal } from "./proof-result"
import { affineRectangle, endX, endY, rectangleSeparation, validRectangle, type Rectangle } from "./rectangles"

export { checkVisualFocusOrder, type VisualFocusOptions, type VisualOrderItem } from "./visual-focus"

interface StackingPosition {
  readonly id: string
  readonly zIndex?: number
  readonly paintOrder?: number
  readonly stackingContextId?: string
}

/** Declared context paint order relative to other layers in its parent. */
export interface StackingContext {
  readonly id: string
  readonly parentId?: string
  readonly zIndex: number
  readonly paintOrder?: number
}

/** Concrete viewport rectangle and its layer. */
export interface StackingOverlay extends StackingPosition, Rectangle<number> {
  readonly zIndex: number
  readonly pointerEvents?: "auto" | "none"
  readonly ariaHidden?: boolean
  readonly opacity?: number | Interval
  readonly isIntentionalDialog?: boolean
}

export interface FocusTarget extends StackingPosition, Rectangle<number> {}
export interface FocusNotObscuredSpec {
  readonly viewportWidth?: number
  readonly viewportHeight: number
  readonly scrollPaddingTop: number
  readonly scrollPaddingBottom: number
  readonly fixedTopHeight: number
  readonly fixedBottomHeight: number
  readonly targets: readonly FocusTarget[]
  readonly floatingOverlays?: readonly StackingOverlay[]
  readonly stackingContexts?: readonly StackingContext[]
}

type StackResult = Omit<LayoutCheckResult, "spec"> & { readonly linearSpec: LinearSpec }
const asStackResult = ({ spec, ...result }: LayoutCheckResult): StackResult => ({ ...result, linearSpec: spec })

const validLayer = (layer: StackingPosition): boolean =>
  (layer.zIndex === undefined || Number.isSafeInteger(layer.zIndex)) && (layer.paintOrder === undefined || Number.isSafeInteger(layer.paintOrder))

const stackingTree = (contexts: readonly StackingContext[], ruleId: string) => {
  const { byId, diagnostics } = checkHierarchy(contexts, (context) => (context.parentId === "root" ? undefined : context.parentId), ruleId)
  for (const context of contexts) {
    if (context.id === "root" || !validLayer(context))
      diagnostics.push(modelIssue(ruleId, context.id, "Invalid declared stacking context. The root context is implicit, and layer positions must be integers."))
  }
  return { byId, diagnostics }
}

const contextPath = (id: string, byId: ReadonlyMap<string, StackingContext>): readonly StackingContext[] | undefined => {
  const path: StackingContext[] = []
  let current = id
  while (current !== "root") {
    const context = byId.get(current)
    if (context === undefined) return undefined
    path.push(context)
    current = context.parentId ?? "root"
  }
  return path.reverse()
}

type PaintRelation = "above" | "below" | "unknown"

const compareLayers = (target: StackingPosition, overlay: StackingPosition): PaintRelation => {
  const targetZ = target.zIndex ?? 0
  const overlayZ = overlay.zIndex ?? 0
  if (targetZ !== overlayZ) return overlayZ > targetZ ? "above" : "below"
  if (target.paintOrder === undefined || overlay.paintOrder === undefined || target.paintOrder === overlay.paintOrder) return "unknown"
  return overlay.paintOrder > target.paintOrder ? "above" : "below"
}

const paintRelation = (target: StackingPosition, overlay: StackingPosition, byId: ReadonlyMap<string, StackingContext>): PaintRelation => {
  const targetContext = target.stackingContextId ?? "root"
  const overlayContext = overlay.stackingContextId ?? "root"
  if (targetContext === overlayContext) return compareLayers(target, overlay)
  const targetPath = contextPath(targetContext, byId)
  const overlayPath = contextPath(overlayContext, byId)
  if (targetPath === undefined || overlayPath === undefined) return "unknown"
  let index = 0
  while (index < targetPath.length && index < overlayPath.length && targetPath[index]!.id === overlayPath[index]!.id) index += 1
  return compareLayers(targetPath[index] ?? target, overlayPath[index] ?? overlay)
}

const opacityRange = (opacity: number | Interval): Interval => (typeof opacity === "number" ? { lo: opacity, hi: opacity } : opacity)
const unit = (value: number): boolean => nonnegative(value) && value <= 1
const validOpacity = ({ lo, hi }: Interval): boolean => unit(lo) && unit(hi) && lo <= hi

const rectangleIssues = (items: readonly (Rectangle<number> & StackingPosition)[], overlays: readonly StackingOverlay[], ruleId: string) => {
  const { diagnostics } = checkHierarchy([...items, ...overlays], () => undefined, ruleId)
  for (const item of [...items, ...overlays]) {
    if (!validLayer(item) || !validRectangle(item))
      diagnostics.push(modelIssue(ruleId, item.id, "Stacking rectangles require finite coordinates, nonnegative dimensions, and integral layer positions."))
  }
  for (const overlay of overlays) {
    if (overlay.opacity !== undefined && !validOpacity(opacityRange(overlay.opacity))) {
      diagnostics.push(modelIssue(ruleId, overlay.id, "Overlay opacity must be an ordered interval between zero and one."))
    }
  }
  return diagnostics
}

const overlapGoal = (
  target: Rectangle<number> & StackingPosition,
  overlay: StackingOverlay,
  tree: ReadonlyMap<string, StackingContext>,
  ruleId: string
): LayoutGoal | undefined => {
  const relation = paintRelation(target, overlay, tree)
  if (relation === "below") return undefined
  const id = `${target.id}_clears_${overlay.id}`
  const message =
    relation === "unknown"
      ? `Overlay '${overlay.id}' intersects '${target.id}', and their relative paint order is unspecified.`
      : `Overlay '${overlay.id}' is painted above and overlaps '${target.id}'.`
  const counterexample = `target=(${target.x},${target.y},${target.width},${target.height}); overlay=(${overlay.x},${overlay.y},${overlay.width},${overlay.height}); paint order=${relation}`
  return orGoal(id, rectangleSeparation(id, affineRectangle(target), affineRectangle(overlay)), {
    ruleId,
    location: `${target.id}<-${overlay.id}`,
    message,
    counterexample,
    uncertain: relation === "unknown",
  })
}

/** Check declared scroll clearance and the supplied focused rectangles at their focused scroll positions. */
export const checkFocusNotObscured = (spec: FocusNotObscuredSpec): StackResult => {
  const ruleId = "screenproof/focus-not-obscured"
  const overlays = spec.floatingOverlays ?? []
  const { byId, diagnostics } = stackingTree(spec.stackingContexts ?? [], ruleId)
  diagnostics.push(...rectangleIssues(spec.targets, overlays, ruleId))
  const { viewportWidth, viewportHeight, scrollPaddingTop, scrollPaddingBottom, fixedTopHeight, fixedBottomHeight } = spec
  if (
    ![viewportHeight, scrollPaddingTop, scrollPaddingBottom, fixedTopHeight, fixedBottomHeight].every(nonnegative) ||
    (viewportWidth !== undefined && !nonnegative(viewportWidth))
  ) {
    diagnostics.push(modelIssue(ruleId, "viewport", "Viewport dimensions, fixed chrome, and scroll padding must be finite and nonnegative."))
  }
  const top = { ruleId: "screenproof/focus-obscured-top", location: "scroll-padding-top", message: "Fixed top chrome exceeds the declared scroll padding." }
  const bottom = { ruleId: "screenproof/focus-obscured-bottom", location: "scroll-padding-bottom", message: "Fixed bottom chrome exceeds the declared scroll padding." }
  const goals = [
    atomGoal("scroll_pad_top", lConst(scrollPaddingTop), ">=", lConst(fixedTopHeight), top),
    atomGoal("scroll_pad_bottom", lConst(scrollPaddingBottom), ">=", lConst(fixedBottomHeight), bottom),
  ]
  if (diagnostics.length === 0) {
    const paddedHeight = lSub(lSub(lConst(viewportHeight), lConst(scrollPaddingTop)), lConst(scrollPaddingBottom))
    const visibleBottom = lSub(lConst(viewportHeight), lConst(fixedBottomHeight))
    for (const target of spec.targets) {
      if (target.width === 0 || target.height === 0) {
        diagnostics.push(modelIssue(ruleId, target.id, "A zero-area focus target has no visible area to certify."))
        continue
      }
      const rect = affineRectangle(target)
      goals.push(
        atomGoal(`${target.id}_fits_scrollport`, paddedHeight, ">=", rect.height, {
          ruleId: "screenproof/focus-scrollport-too-small",
          location: target.id,
          message: `The padded scrollport cannot fit the box for '${target.id}'.`,
        }),
        atomGoal(`${target.id}_clear_top`, rect.y, ">=", lConst(fixedTopHeight), {
          ...top,
          location: target.id,
          message: `Focused target '${target.id}' crosses the top of the clear viewport.`,
          counterexample: `y=${target.y}`,
        }),
        atomGoal(`${target.id}_clear_bottom`, endY(rect), "<=", visibleBottom, {
          ...bottom,
          location: target.id,
          message: `Focused target '${target.id}' crosses the bottom of the clear viewport.`,
          counterexample: `y=${target.y}; height=${target.height}`,
        })
      )
      if (viewportWidth !== undefined) {
        const outside = {
          ruleId: "screenproof/focus-obscured-horizontal",
          location: target.id,
          message: `Focused target '${target.id}' crosses a horizontal edge of the viewport.`,
          counterexample: `x=${target.x}; width=${target.width}; viewport width=${viewportWidth}`,
        }
        goals.push(atomGoal(`${target.id}_clear_left`, rect.x, ">=", lConst(0), outside), atomGoal(`${target.id}_clear_right`, endX(rect), "<=", lConst(viewportWidth), outside))
      }
      for (const overlay of overlays) {
        if (opacityRange(overlay.opacity ?? 1).hi === 0) continue
        const overlap = overlapGoal(target, overlay, byId, "screenproof/focus-obscured-overlay")
        if (overlap !== undefined) goals.push(overlap)
      }
    }
  }
  const result = asStackResult(finishLayoutProof({ ruleId, name: "focus_not_obscured", goals, diagnostics, details: spec }))
  if (spec.targets.length !== 0 || result.status !== "proved") return result
  // Padding checks can fail without a target, but they cannot establish target visibility.
  const { receipt: _receipt, ...paddingResult } = result
  return { ...paddingResult, status: "not-applicable" }
}

export interface SensitiveActionNode extends StackingPosition, Rectangle<number> {
  readonly zIndex: number
  /** Each interval gives the possible opacity of one ancestor. */
  readonly ancestorOpacities?: readonly (number | Interval)[]
  readonly minVisibleOpacity?: number
}

export interface ClickjackingSpec {
  readonly actions: readonly SensitiveActionNode[]
  readonly overlays: readonly StackingOverlay[]
  readonly stackingContexts?: readonly StackingContext[]
  /** Value of the enforced frame-ancestors directive. Undefined means the directive is absent. */
  readonly frameAncestorsCsp?: string
}

type FramePolicy =
  | { readonly status: "restricted"; readonly sources: readonly string[] }
  | { readonly status: "unrestricted"; readonly reason: string }
  | { readonly status: "unsupported"; readonly reason: string }

const framePolicy = (policy: string | undefined): FramePolicy => {
  if (policy === undefined) return { status: "unrestricted", reason: "An enforced frame-ancestors directive is missing." }
  if (/[;,]/.test(policy)) return { status: "unsupported", reason: "Expected the value of one enforced frame-ancestors directive." }
  const trim = policy.replace(/^[\t\n\f\r ]+|[\t\n\f\r ]+$/g, "")
  const sources = trim.length === 0 ? [] : trim.split(/[\t\n\f\r ]+/)
  for (const source of sources) {
    if (/^'(?:none|self)'$/i.test(source)) continue
    // A scheme, wildcard host or port, or an HTTP source admits an ancestor outside the restricted policy.
    if (
      source === "*" ||
      /^[a-z][a-z0-9+.-]*:$/i.test(source) ||
      /^(?:[a-z][a-z0-9+.-]*:\/\/)?(?:\*\.)?[a-z0-9.-]+:\*(?:\/|$)/i.test(source) ||
      /^(?:[a-z][a-z0-9+.-]*:\/\/)?\*(?:\.|[:/]|$)/i.test(source) ||
      /^http:\/\//i.test(source)
    ) {
      return { status: "unrestricted", reason: `Frame ancestor source '${source}' is broader than an explicit HTTPS origin.` }
    }
    const host = /^https:\/\/([a-z0-9](?:[a-z0-9.-]*[a-z0-9])?)(?::(\d+))?(?:\/[^\s?#]*)?$/i.exec(source)
    if (host !== null && (host[2] === undefined || Number(host[2]) <= 65_535) && !host[1]!.includes("..")) continue
    return { status: "unsupported", reason: `Cannot establish the restriction of frame ancestor source '${source}'.` }
  }
  return { status: "restricted", sources }
}

const productExpr = (values: readonly number[]): LinearExpr => values.reduce<LinearExpr>((left, value) => ({ kind: "mul", left, right: lConst(value) }), lConst(1))

const opacityDisplay = (chain: readonly Interval[]): Interval =>
  chain.reduce((product, { lo, hi }) => intervalClamp(intervalMul(product, { lo: lo === 0 ? 0 : nextDown(lo), hi: hi === 1 ? 1 : nextUp(hi) }), 0, 1), pointInterval(1))

/** Prove the declared sensitive action opacity and protection from higher-painted overlays. */
export const checkInContextClickjacking = (spec: ClickjackingSpec): StackResult & { readonly effectiveOpacities: Readonly<Record<string, Interval>> } => {
  const ruleId = "screenproof/clickjacking"
  const { byId, diagnostics } = stackingTree(spec.stackingContexts ?? [], ruleId)
  diagnostics.push(...rectangleIssues(spec.actions, spec.overlays, ruleId))
  const validStack = diagnostics.length === 0
  const policy = framePolicy(spec.frameAncestorsCsp)
  const frameRule = "screenproof/clickjacking-frame-ancestors"
  if (policy.status === "unrestricted") {
    diagnostics.push({ ruleId: frameRule, location: "csp:frame-ancestors", message: policy.reason, severity: "error", proofLevel: "static-ir-proved" })
  } else if (policy.status === "unsupported") {
    diagnostics.push(modelIssue(frameRule, "csp:frame-ancestors", policy.reason))
  }
  const effectiveOpacities = new Map<string, Interval>()
  const goals: LayoutGoal[] = []
  for (const action of spec.actions) {
    const chain = (action.ancestorOpacities ?? []).map(opacityRange)
    const minOpacity = action.minVisibleOpacity ?? 0.9
    if (!chain.every(validOpacity) || !unit(minOpacity) || chain.length > 128) {
      diagnostics.push(modelIssue(ruleId, action.id, "Action opacity requires a chain of at most 128 ordered intervals between zero and one and a threshold in the same range."))
      continue
    }
    if (action.width === 0 || action.height === 0) {
      diagnostics.push(modelIssue(ruleId, action.id, "A zero-area sensitive action has no visible area to certify."))
      continue
    }
    const lower = chain.map(({ lo }) => lo)
    // Nonnegative independent factors attain the minimum at their lower endpoints.
    effectiveOpacities.set(action.id, opacityDisplay(chain))
    goals.push(
      atomGoal(`${action.id}_opacity_min`, productExpr(lower), ">=", lConst(minOpacity), {
        ruleId: "screenproof/clickjacking-opacity",
        location: action.id,
        message: `Sensitive action '${action.id}' can fall below the declared opacity threshold of ${minOpacity}.`,
        counterexample: `ancestor opacities=[${lower.join(", ")}]`,
      })
    )
    if (!validStack) continue
    for (const overlay of spec.overlays) {
      if (overlay.pointerEvents === "none" && opacityRange(overlay.opacity ?? 1).hi === 0) continue
      const overlap = overlapGoal(action, overlay, byId, "screenproof/clickjacking-overlay")
      if (overlap !== undefined) goals.push(overlap)
    }
  }
  const result = finishLayoutProof({ ruleId, name: "incontext_clickjacking", goals, diagnostics, details: { spec, policy } })
  return { ...asStackResult(result), effectiveOpacities: Object.fromEntries(effectiveOpacities) }
}
