import { emitLayoutSmt2, lConst, linearConstraint, lowerLinearSpec, lVar, normalizeLinearExpr, type LinearConstraint, type LinearSpec } from "../../check/layout/constraints"
import { checkExactLayout, formatLinearWitness } from "../../check/layout/linear-proof"
import type { FocusNotObscuredSpec } from "../../check/layout/stacking"
import { styleAnchors, type CssValue } from "./cascade"
import { boxEdge, boxSize, cssKeyword, defaultLength, ownLayoutIssue } from "./focus-box"
import { addLengths, px, type CssLength } from "./lengths"
import type { MediaEnvironment } from "./media"
import { caseId, lowerCases, type CssCaseSite, type Modeled, type ModelInput } from "./model"
import { cssText } from "./syntax"

export interface FixedHeaderHint {
  readonly selector: string
  readonly file: string
  readonly line: number
  readonly position: "fixed" | "sticky"
  readonly top: string
  readonly heightPx?: number
  readonly hasScrollPaddingTop: boolean
  readonly scrollPaddingTopPx?: number
}

export interface CssFocusCase {
  readonly site: CssCaseSite
  readonly position: "fixed" | "sticky"
  readonly edge: "top" | "bottom"
  readonly viewport: MediaEnvironment
  readonly inset: CssLength
  readonly height: CssLength
  readonly clearance: CssLength
  readonly scrollPadding: CssLength
  readonly paddingDeclared: boolean
}

export interface CssFocusDecision {
  readonly status: "proved" | "refuted" | "inconclusive"
  readonly checked: number
  readonly message?: string
  readonly counterexample?: string
  readonly constraints: readonly string[]
}

const onlyNumbers = (length: CssLength): number | undefined => {
  if (length.length !== 1 || length[0]?.constraints.length !== 0) return undefined
  const result = normalizeLinearExpr(length[0].expression)
  return result.ok && Object.keys(result.form.coeffs).length === 0 ? result.form.constant : undefined
}

export const toFocusHints = (model: CssFocusCase): { readonly header?: FixedHeaderHint; readonly spec?: FocusNotObscuredSpec } => {
  if (model.edge !== "top") return {}
  const top = onlyNumbers(model.inset)
  const height = onlyNumbers(model.height)
  const padding = onlyNumbers(model.scrollPadding)
  if (top !== 0) return {}
  const header: FixedHeaderHint = {
    selector: model.site.selector,
    file: model.site.file,
    line: model.site.line,
    position: model.position,
    top: "0",
    ...(height === undefined ? {} : { heightPx: height }),
    hasScrollPaddingTop: model.paddingDeclared,
    ...(padding === undefined || !model.paddingDeclared ? {} : { scrollPaddingTopPx: padding }),
  }
  // This compatibility export represents only the declared clearance. It has no target rectangles.
  const spec =
    height === undefined || padding === undefined
      ? undefined
      : {
          viewportHeight: Math.max(height, padding, 1),
          scrollPaddingTop: padding,
          scrollPaddingBottom: 0,
          fixedTopHeight: height,
          fixedBottomHeight: 0,
          targets: [],
        }
  return spec === undefined ? { header } : { header, spec }
}

export const viewportConstraints = (env: MediaEnvironment): readonly LinearConstraint[] => {
  const conditions: LinearConstraint[] = []
  for (const [name, axis] of [
    ["vw", env.width],
    ["vh", env.height],
  ] as const) {
    conditions.push(linearConstraint(`${name}_positive`, lVar(name), ">", lConst(0)))
    if (axis.lo === axis.hi) conditions.push(linearConstraint(`${name}_exact`, lVar(name), "=", lConst(axis.lo)))
    else if (axis.lo > 0) conditions.push(linearConstraint(`${name}_min`, lVar(name), ">", lConst(axis.lo)))
    if (axis.lo !== axis.hi && Number.isFinite(axis.hi)) conditions.push(linearConstraint(`${name}_max`, lVar(name), "<", lConst(axis.hi)))
  }
  if (env.orientation !== undefined) conditions.push(linearConstraint("orientation", lVar("vw"), env.orientation === "portrait" ? "<=" : ">", lVar("vh")))
  return conditions
}

/** Decide the author-defined scroll alignment clearance over feasible viewport cells. */
export const checkCssFocusClearance = (model: CssFocusCase): CssFocusDecision => {
  const constraints: string[] = []
  let checked = 0
  let incomplete: string | undefined
  for (const chrome of model.clearance)
    for (const scroll of model.scrollPadding) {
      const conditions = [...viewportConstraints(model.viewport), ...chrome.constraints, ...scroll.constraints].map((condition, index) => ({
        ...condition,
        id: `assumption_${index}`,
      }))
      const spec: LinearSpec = {
        name: `css_${model.edge}_clearance`,
        logic: "QF_LRA",
        variables: [{ name: "vw" }, { name: "vh" }],
        constraints: conditions,
        property: linearConstraint("scroll_clears_painted_edge", scroll.expression, ">=", chrome.expression),
      }
      const decision = checkExactLayout(lowerLinearSpec(spec))
      if (decision.assumptions.status === "infeasible") continue
      constraints.push(emitLayoutSmt2(spec))
      if (decision.assumptions.status === "inconclusive") {
        incomplete = decision.assumptions.reason
        continue
      }
      const check = decision.checks[0]
      if (check?.status === "refuted")
        return {
          status: "refuted",
          checked: ++checked,
          constraints,
          message: `The declared scroll-padding-${model.edge} can place the scroll alignment line inside the authored ${model.position} edge clearance.`,
          counterexample: JSON.stringify({ selector: model.site.selector, match: model.site.match, media: model.site.environment, geometry: formatLinearWitness(check.witness) }),
        }
      if (check?.status === "inconclusive") incomplete = check.reason
      if (check?.status === "proved") checked += 1
    }
  if (incomplete !== undefined || checked === 0)
    return { status: "inconclusive", checked, constraints, message: incomplete ?? "No feasible viewport can establish the declared edge clearance." }
  return { status: "proved", checked, constraints }
}

const nonzeroGeometryCandidate = (property: string): boolean => property === "position"

const neededContainingBlockEvidence = new Map([
  ["transform", "none"],
  ["translate", "none"],
  ["scale", "none"],
  ["rotate", "none"],
  ["perspective", "none"],
  ["filter", "none"],
  ["backdrop-filter", "none"],
  ["contain", "none"],
  ["content-visibility", "visible"],
  ["will-change", "auto"],
  ["zoom", "1"],
])

const get = (value: CssValue<CssLength>, description: string): CssLength | string =>
  value.kind === "value" ? value.value : value.kind === "unknown" ? value.reason : `Cannot determine ${description}.`

export const lowerFocus = (input: ModelInput): readonly Modeled<CssFocusCase>[] => {
  const lower = (edge: CssFocusCase["edge"]): readonly Modeled<CssFocusCase>[] =>
    lowerCases<CssFocusCase>("focus", input, styleAnchors(input.rules, nonzeroGeometryCandidate), (values, cascade, site) => {
      const position = cssKeyword(values, "position", ["fixed", "sticky", "absolute", "relative", "static", "-webkit-sticky"])
      if (position.kind === "unknown") return position.reason
      if (position.kind !== "value" || !["fixed", "sticky", "-webkit-sticky"].includes(position.value)) return undefined
      const kind = position.value === "fixed" ? "fixed" : "sticky"
      const display = cssKeyword(values, "display", [
        "none",
        "contents",
        "block",
        "inline",
        "flow-root",
        "inline-block",
        "flex",
        "inline-flex",
        "grid",
        "inline-grid",
        "table",
        "list-item",
      ])
      const visibility = cssKeyword(values, "visibility", ["hidden", "collapse", "visible"])
      if (display.kind === "unknown") return display.reason
      if (visibility.kind === "unknown") return visibility.reason
      if ((display.kind === "value" && (display.value === "none" || display.value === "contents")) || (visibility.kind === "value" && visibility.value !== "visible"))
        return undefined

      const inset = boxEdge(values, "inset", edge, "vh")
      if (inset.kind === "unknown") return inset.reason
      if (inset.kind !== "value" || inset.value === "auto") {
        if (edge === "bottom") return undefined
        const otherEdge = boxEdge(values, "inset", "bottom", "vh")
        return otherEdge.kind !== "value" || otherEdge.value === "auto" ? "fixed or sticky positioning has no resolved viewport edge" : undefined
      }
      const layout = ownLayoutIssue(values)
      if (layout !== undefined) return layout
      const rootWriting = cssKeyword(values, "writing-mode", ["horizontal-tb", "vertical-lr", "vertical-rl", "sideways-lr", "sideways-rl"], true)
      if (rootWriting.kind === "unknown" || (rootWriting.kind === "value" && rootWriting.value !== "horizontal-tb"))
        return "root scroll padding and logical insets need the active writing mode"
      if (cascade.hasAncestorDeclaration("writing-mode") && cascade.declarationsFor("writing-mode").some((decl) => cssText(decl.value).toLowerCase() !== "horizontal-tb"))
        return "an intermediate ancestor can change the writing mode"
      for (const [property, neutral] of neededContainingBlockEvidence) {
        if (cascade.hasAncestorDeclaration(property) && cascade.declarationsFor(property).some((decl) => cssText(decl.value).toLowerCase() !== neutral))
          return `an ancestor can change the ${kind} containing block through '${property}'`
      }
      if (
        kind === "sticky" &&
        ["overflow", "overflow-y", "overflow-x"].some(
          (property) =>
            cascade.hasAncestorDeclaration(property) && cascade.declarationsFor(property).some((decl) => !["visible", "clip"].includes(cssText(decl.value).toLowerCase()))
        )
      )
        return "the nearest sticky scroll container is not established"

      const size = get(boxSize(values, "vh"), "the overlay border box")
      if (typeof size === "string") return size
      const margin = get(defaultLength(boxEdge(values, "margin", edge, "vw"), px(0)), "the overlay margin")
      if (typeof margin === "string") return margin
      const before = addLengths(inset.value, margin)
      const clearance = before === undefined ? undefined : addLengths(before, size)
      if (clearance === undefined) return "the overlay clearance exceeds the piecewise geometry budget"

      const padding = boxEdge(values, "scroll-padding", edge, "vh", true)
      const scrollPadding = get(defaultLength(padding, px(0)), "the root scroll padding")
      if (typeof scrollPadding === "string") return scrollPadding
      return {
        site,
        position: kind,
        edge,
        viewport: cascade.input.environment,
        inset: inset.value,
        height: size,
        clearance,
        scrollPadding,
        paddingDeclared: padding.kind === "value" && padding.value !== "auto",
      }
    })
  return [...lower("top"), ...lower("bottom")]
}

export const cssFocusLocation = (model: CssFocusCase): string => `${caseId(model.site)} scroll-padding-${model.edge}`
