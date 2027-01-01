import type { RuleDiagnostic } from "../../kernel/types"
import { lConst, lScale, lVar, linearConstraint, type LinearConstraint, type LinearExpr, type LinearVar } from "./constraints"
import { atomGoal, checkHierarchy, finishLayoutProof, modelIssue, nonnegative, orGoal, type LayoutCheckResult, type LayoutGoal } from "./proof-result"
import { compareRat, decimalRational, mulRat } from "./rational"
import { endX, endY, rectangleSeparation, type Rectangle } from "./rectangles"

export type { LayoutCheckResult } from "./proof-result"

export const INTENTIONAL_OVERLAY_ROLES = new Set(["dialog", "tooltip", "popover", "menu", "alertdialog", "listbox"])

/** All box coordinates are in CSS pixels, relative to the same viewport. */
export interface LayoutBox extends Rectangle<LinearExpr> {
  readonly id: string
  readonly role?: string
  readonly isPopover?: boolean
  readonly pointerEvents?: "auto" | "none"
  readonly ariaHidden?: boolean
  readonly overflow?: "visible" | "hidden" | "clip" | "auto" | "scroll"
  readonly containerId?: string
}

/** An explicit height bound declares the vertical viewport axis as well. */
export interface ViewportRange {
  readonly minWidth: number
  readonly maxWidth: number
  readonly minHeight?: number
  readonly maxHeight?: number
  readonly zoomFactor?: number
}

export const DEFAULT_LAYOUT_VIEWPORT: ViewportRange = { minWidth: 320, maxWidth: 2560 }

export const isIntentionalOverlay = (box: LayoutBox): boolean =>
  box.isPopover === true || box.pointerEvents === "none" || box.ariaHidden === true || (box.role !== undefined && INTENTIONAL_OVERLAY_ROLES.has(box.role))

export const viewportVariables = (viewport: ViewportRange): LinearVar[] => {
  const variables: LinearVar[] = [{ name: "W", min: viewport.minWidth, max: viewport.maxWidth, description: "Viewport width in CSS px" }]
  if (viewport.minHeight !== undefined || viewport.maxHeight !== undefined) {
    variables.push({
      name: "H",
      min: viewport.minHeight ?? 0,
      ...(viewport.maxHeight === undefined ? {} : { max: viewport.maxHeight }),
      description: "Viewport height in CSS px",
    })
  }
  return variables
}

export const validateViewport = (viewport: ViewportRange, ruleId: string, location: string): RuleDiagnostic[] => {
  const { minWidth, maxWidth, minHeight, maxHeight, zoomFactor } = viewport
  if (
    !nonnegative(minWidth) ||
    !nonnegative(maxWidth) ||
    minWidth > maxWidth ||
    (minHeight !== undefined && !nonnegative(minHeight)) ||
    (maxHeight !== undefined && (!nonnegative(maxHeight) || (minHeight ?? 0) > maxHeight)) ||
    (zoomFactor !== undefined && (!Number.isFinite(zoomFactor) || zoomFactor <= 0))
  ) {
    return [modelIssue(ruleId, location, "Viewport dimensions must be finite, nonnegative, ordered bounds, with a positive zoom factor.")]
  }
  return []
}

const setScrollExclusions = (boxes: readonly LayoutBox[], byId: ReadonlyMap<string, LayoutBox>): ReadonlySet<string> => {
  const excluded = new Set<string>()
  for (const box of boxes) {
    let parent = box.containerId === undefined ? undefined : byId.get(box.containerId)
    while (parent !== undefined) {
      if (parent.overflow === "auto" || parent.overflow === "scroll") {
        excluded.add(box.id)
        break
      }
      parent = parent.containerId === undefined ? undefined : byId.get(parent.containerId)
    }
  }
  return excluded
}

/** Prove viewport containment and sibling non-overlap throughout the declared affine domain. */
export const checkLayoutGeometry = (input: {
  readonly name: string
  readonly boxes: readonly LayoutBox[]
  readonly viewport?: ViewportRange
  readonly variables?: readonly LinearVar[]
  readonly extraConstraints?: readonly LinearConstraint[]
}): LayoutCheckResult => {
  const ruleId = "screenproof/layout-geometry"
  const viewport = input.viewport ?? DEFAULT_LAYOUT_VIEWPORT
  const variables = [...viewportVariables(viewport), ...(input.variables ?? [])]
  const diagnostics = validateViewport(viewport, ruleId, input.name)
  const { byId, diagnostics: hierarchyIssues } = checkHierarchy(input.boxes, (box) => box.containerId, ruleId)
  diagnostics.push(...hierarchyIssues)
  const excluded = hierarchyIssues.length === 0 ? setScrollExclusions(input.boxes, byId) : new Set<string>()
  const goals: LayoutGoal[] = []
  const groups = new Map<string | undefined, LayoutBox[]>()
  const viewportHasHeight = viewport.minHeight !== undefined || viewport.maxHeight !== undefined
  for (const box of input.boxes) {
    const location = `${input.name}:${box.id}`
    for (const [axis, dimension] of [
      ["w", box.width],
      ["h", box.height],
    ] as const) {
      goals.push(
        atomGoal(`${box.id}_nonneg_${axis}`, dimension, ">=", lConst(0), {
          ruleId: "screenproof/layout-negative-dimension",
          location,
          message: `Box '${box.id}' has a negative ${axis === "w" ? "width" : "height"} in the declared viewport domain.`,
        })
      )
    }
    if (isIntentionalOverlay(box)) continue
    const siblings = groups.get(box.containerId) ?? []
    siblings.push(box)
    groups.set(box.containerId, siblings)
    if (excluded.has(box.id)) continue
    const horizontal = [
      ["l", box.x, ">=", lConst(0), "left"],
      ["r", endX(box), "<=", lVar("W"), "right"],
    ] as const
    const vertical = [
      ["t", box.y, ">=", lConst(0), "top"],
      ["b", endY(box), "<=", lVar("H"), "bottom"],
    ] as const
    for (const [side, lhs, op, rhs, edge] of viewportHasHeight ? [...horizontal, ...vertical] : horizontal) {
      goals.push(
        atomGoal(`${box.id}_no_overflow_${side}`, lhs, op, rhs, {
          ruleId: "screenproof/layout-overflow",
          location,
          message: `Box '${box.id}' crosses the ${edge} edge of the declared viewport.`,
        })
      )
    }
  }
  for (const boxes of groups.values()) {
    for (const [index, a] of boxes.entries()) {
      for (const b of boxes.slice(index + 1)) {
        const id = `${a.id}_disjoint_${b.id}`
        goals.push(
          orGoal(id, rectangleSeparation(id, a, b), {
            ruleId: "screenproof/layout-overlap",
            location: `${input.name}:${a.id}<>${b.id}`,
            message: `Sibling boxes '${a.id}' and '${b.id}' overlap in the declared viewport domain.`,
          })
        )
      }
    }
  }
  return finishLayoutProof({
    ruleId,
    name: input.name,
    variables,
    constraints: input.extraConstraints ?? [],
    goals,
    diagnostics,
    details: input,
  })
}

/** Rely bounds describe offered width. The guarantee bounds a component's rendered width. */
export interface TroikaComponentContract {
  readonly id: string
  readonly parentId?: string
  readonly relyMinWidth: number
  readonly relyMaxWidth?: number
  readonly guaranteeMaxWidth: number
  /** Descriptive metadata. Verification uses the declared width model. */
  readonly supportsReflow320?: boolean
  readonly minHeight?: number
  /** Offered width, bounded by the viewport or the parent's modeled width. */
  readonly availableWidth?: LinearExpr
  /** Rendered width. When omitted, the contract composes using its maximum-width envelope. */
  readonly renderedWidth?: LinearExpr
}

const troikaDomain = (viewport: ViewportRange): { readonly variables: LinearVar[]; readonly constraints: readonly LinearConstraint[] } => {
  const variables = viewportVariables(viewport)
  const zoom = viewport.zoomFactor
  if (zoom === undefined || zoom <= 1) return { variables, constraints: [] }
  const rangeMin = mulRat(decimalRational(viewport.minWidth), decimalRational(zoom))
  if (compareRat(rangeMin, decimalRational(1280)) <= 0) return { variables, constraints: [] }
  variables[0] = { name: "W", max: viewport.maxWidth, description: "Viewport width including reflow at the declared zoom" }
  return {
    variables,
    constraints: [linearConstraint("zoom_min_width", lScale(zoom, lVar("W")), ">=", lConst(1280))],
  }
}

/** P12 verifies width reliance, rendered-size bounds, and parent/child guarantee compatibility. */
export const checkTroikaContracts = (contracts: readonly TroikaComponentContract[], viewport: ViewportRange = DEFAULT_LAYOUT_VIEWPORT): LayoutCheckResult => {
  const ruleId = "screenproof/troika-reflow"
  const name = "troika_reflow"
  const { byId, diagnostics } = checkHierarchy(contracts, (contract) => contract.parentId, ruleId)
  const viewportIssues = validateViewport(viewport, ruleId, name)
  diagnostics.push(...viewportIssues)
  const { variables, constraints } = viewportIssues.length === 0 ? troikaDomain(viewport) : { variables: [], constraints: [] }
  const goals: LayoutGoal[] = []
  for (const contract of contracts) {
    const { id, relyMinWidth, relyMaxWidth, guaranteeMaxWidth, minHeight } = contract
    if (
      !nonnegative(relyMinWidth) ||
      !nonnegative(guaranteeMaxWidth) ||
      (relyMaxWidth !== undefined && (!nonnegative(relyMaxWidth) || relyMaxWidth < relyMinWidth)) ||
      (minHeight !== undefined && !nonnegative(minHeight))
    ) {
      diagnostics.push(modelIssue(ruleId, id, "Component width and height bounds must be finite, nonnegative, and ordered."))
      continue
    }
    const parent = contract.parentId === undefined ? undefined : byId.get(contract.parentId)
    const capacity = parent === undefined ? lVar("W") : (parent.renderedWidth ?? lConst(parent.guaranteeMaxWidth))
    const offered = contract.availableWidth ?? capacity
    const declared = lConst(guaranteeMaxWidth)
    const rendered = contract.renderedWidth ?? declared
    goals.push(
      atomGoal(`${id}_reflow_min`, offered, ">=", lConst(relyMinWidth), {
        ruleId: "screenproof/troika-rely-reflow",
        location: id,
        message: `Component '${id}' can receive less than its minimum relied-on width of ${relyMinWidth}px.`,
      }),
      atomGoal(`${id}_wcag_reflow`, rendered, "<=", offered, {
        ruleId: "screenproof/wcag-reflow",
        location: id,
        message: `Component '${id}' rendered width or declared width envelope can exceed its offered width.`,
      })
    )
    if (contract.availableWidth !== undefined) {
      goals.push(
        atomGoal(`${id}_available_width`, offered, "<=", capacity, {
          ruleId: "screenproof/troika-rely-mismatch",
          location: id,
          message: `Component '${id}' is offered more width than ${parent === undefined ? "the viewport" : `parent '${parent.id}'`} provides in the model.`,
        })
      )
    }
    if (relyMaxWidth !== undefined)
      goals.push(
        atomGoal(`${id}_rely_max`, offered, "<=", lConst(relyMaxWidth), {
          ruleId: "screenproof/troika-rely-mismatch",
          location: id,
          message: `Component '${id}' can receive more than its maximum relied-on width of ${relyMaxWidth}px.`,
        })
      )
    if (contract.renderedWidth !== undefined) {
      const failure = { ruleId: "screenproof/troika-guarantee-violation", location: id, message: `Component '${id}' can render outside its declared width bounds.` }
      goals.push(atomGoal(`${id}_guarantee_min`, rendered, ">=", lConst(0), failure), atomGoal(`${id}_guarantee_max`, rendered, "<=", declared, failure))
    }
    if (minHeight !== undefined && variables.some((variable) => variable.name === "H"))
      goals.push(
        atomGoal(`${id}_height`, lConst(minHeight), "<=", lVar("H"), {
          ruleId: "screenproof/troika-rely-reflow",
          location: id,
          message: `Component '${id}' can receive less than its declared minimum height of ${minHeight}px.`,
        })
      )
    if (parent === undefined) continue
    const location = `${parent.id}->${id}`
    goals.push(
      atomGoal(`${id}_guarantee_in_parent`, declared, "<=", lConst(parent.guaranteeMaxWidth), {
        ruleId: "screenproof/troika-guarantee-violation",
        location,
        message: `Child '${id}' has a larger width guarantee than parent '${parent.id}'.`,
      })
    )
    if (parent.relyMaxWidth !== undefined)
      goals.push(
        atomGoal(`${id}_rely_in_parent`, lConst(relyMinWidth), "<=", lConst(parent.relyMaxWidth), {
          ruleId: "screenproof/troika-rely-mismatch",
          location,
          message: `Parent '${parent.id}' maximum relied-on width cannot meet child '${id}' minimum relied-on width.`,
        })
      )
  }
  return finishLayoutProof({ ruleId, name, variables, constraints, goals, diagnostics, details: { viewport, contracts } })
}
