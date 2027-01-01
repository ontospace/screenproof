import { typedValue } from "../../lang/css/declaration"
import { emitLayoutSmt2, lAdd, lConst, linearConstraint, lowerLinearSpec, lSub, lVar, type LinearConstraint, type LinearSpec } from "../../check/layout/constraints"
import { checkExactLayout, formatLinearWitness, type LinearWitness } from "../../check/layout/linear-proof"
import { parseColor } from "../../check/color/contrast"
import { Cascade, emptyCell, type CssValue } from "./cascade"
import { colorPropertyValue, paintIssue, readBackgroundColor, singleColor } from "./color"
import { canKeyboardFocus, documentElementId, type CssDocument, type DocumentElement } from "./document"
import { boxEdge, boxSize, cssKeyword, defaultLength, ownLayoutIssue } from "./focus-box"
import { viewportConstraints } from "./focus"
import { addLengths, px, type CssLength, type LengthPiece } from "./lengths"
import { describeMedia, type MediaEnvironment } from "./media"
import type { CssIncomplete, ModelInput } from "./model"
import { ROOT_SELECTOR } from "./selectors"
import { cssValueText, StyleValues } from "./values"

export interface FocusGeometryDecision {
  readonly status: "proved" | "refuted" | "inconclusive"
  readonly document: string
  readonly line: number
  readonly target: string
  readonly overlay: string
  readonly environment: string
  readonly constraints: readonly string[]
  readonly witness?: LinearWitness
  readonly message: string
}

interface Rectangle {
  readonly x: LengthPiece
  readonly y: LengthPiece
  readonly width: LengthPiece
  readonly height: LengthPiece
}

interface ViewportBox {
  readonly layer: number
  readonly node: DocumentElement
  readonly kind: "fixed"
  readonly parts: readonly Rectangle[]
  readonly opaque: boolean
}

export interface DocumentFocusReport {
  readonly decisions: readonly FocusGeometryDecision[]
  readonly incomplete: readonly CssIncomplete[]
}

const displayWords = [
  "none",
  "contents",
  "block",
  "inline",
  "inline-block",
  "flow-root",
  "flex",
  "inline-flex",
  "grid",
  "inline-grid",
  "table",
  "table-row",
  "table-cell",
  "list-item",
]
const transparent = (values: StyleValues): boolean => {
  const opacity = values.read("opacity", [], (tokens) => ({ kind: "value", value: typedValue("opacity", cssValueText(tokens)) }))
  return opacity.kind === "value" && opacity.value === 0
}

const value = <T>(result: CssValue<T>, fallback: string): T | string => (result.kind === "value" ? result.value : result.kind === "unknown" ? result.reason : fallback)

const orientedOrigin = (values: StyleValues, size: CssLength, axis: "vh" | "vw"): CssLength | string => {
  const start = axis === "vh" ? "top" : "left"
  const end = axis === "vh" ? "bottom" : "right"
  const startInset = boxEdge(values, "inset", start, axis)
  if (startInset.kind === "unknown") return startInset.reason
  const fromStart = startInset.kind === "value" && startInset.value !== "auto"
  const inset = fromStart ? startInset : boxEdge(values, "inset", end, axis)
  if (inset.kind === "unknown") return inset.reason
  if (inset.kind !== "value" || inset.value === "auto") return `automatic ${axis === "vh" ? "vertical" : "horizontal"} positioning needs flow geometry`
  const margin = boxEdge(values, "margin", fromStart ? start : end, "vw")
  if (margin.kind === "value" && margin.value === "auto") return "auto margins need the full positioned containing block equation"
  const fixedMargin = value(defaultLength(margin, px(0)), "margin is unresolved")
  if (typeof fixedMargin === "string") return fixedMargin
  const offset = addLengths(inset.value, fixedMargin)
  if (offset === undefined) return "positioned inset plus margin exceeds the geometry case limit"
  if (fromStart) return offset
  const combined = addLengths(size, offset)
  return combined === undefined ? "right/bottom anchoring exceeds the geometry case limit" : combined.map((part) => ({ ...part, expression: lSub(lVar(axis), part.expression) }))
}

const box = (input: ModelInput, document: CssDocument, node: DocumentElement, focused: DocumentElement, environment: MediaEnvironment): ViewportBox | string | undefined => {
  const cascade = new Cascade({
    rules: input.rules,
    sheet: input.sheet,
    media: input.media,
    environment,
    anchor: ROOT_SELECTOR,
    cell: emptyCell(),
    knownFileOrder: true,
    document: { subject: node, root: document.root, focused },
  })
  const values = new StyleValues(cascade, input.options.sharedCustomProperties)
  const position = cssKeyword(values, "position", ["static", "relative", "absolute", "fixed", "sticky", "-webkit-sticky"])
  if (position.kind === "unknown") return position.reason
  if (position.kind !== "value" || (position.value !== "fixed" && position.value !== "sticky" && position.value !== "-webkit-sticky")) return undefined
  if (node.attributes.has("hidden")) return undefined
  const display = cssKeyword(values, "display", displayWords)
  if (display.kind === "unknown") return display.reason
  if (display.kind === "value" && (display.value === "none" || display.value === "contents")) return undefined
  const visibility = cssKeyword(values, "visibility", ["visible", "hidden", "collapse"])
  if (visibility.kind === "unknown") return visibility.reason
  if (visibility.kind === "value" && visibility.value !== "visible") return undefined
  if (transparent(values)) return undefined
  if (position.value !== "fixed") return "sticky position needs scroll position and containing block geometry"
  if (node.parent !== document.body) return "the fixed element needs its actual ancestor stacking and containing block model"

  const localIssue = ownLayoutIssue(values)
  if (localIssue !== undefined) return localIssue
  for (let ancestor = cascade.forParent(); ancestor !== undefined; ancestor = ancestor.forParent()) {
    const surrounding = new StyleValues(ancestor, input.options.sharedCustomProperties)
    const issue = ownLayoutIssue(surrounding)
    if (issue !== undefined) return `ancestor: ${issue}`
    const surroundingDisplay = cssKeyword(surrounding, "display", displayWords)
    if (surroundingDisplay.kind === "unknown") return surroundingDisplay.reason
    if (surroundingDisplay.kind === "value" && surroundingDisplay.value === "none") return undefined
    const mayHide = cssKeyword(surrounding, "visibility", ["visible", "hidden", "collapse"])
    if (mayHide.kind === "unknown") return mayHide.reason
    if (visibility.kind !== "value" && mayHide.kind === "value" && mayHide.value !== "visible") return undefined
    for (const [property, neutral] of [
      ["filter", "none"],
      ["backdrop-filter", "none"],
      ["will-change", "auto"],
      ["contain", "none"],
      ["content-visibility", "visible"],
      ["clip-path", "none"],
      ["mask-image", "none"],
    ] as const) {
      const effect = surrounding.read(property, [], (tokens) => ({ kind: "value", value: cssValueText(tokens).toLowerCase() }))
      if (effect.kind === "unknown") return effect.reason
      if (effect.kind === "value" && effect.value !== neutral && effect.value !== "initial") return `ancestor '${property}' can change viewport positioning or paint`
    }
  }
  if (["button", "input", "textarea", "select"].includes(node.tag)) {
    for (const [field, aliases] of [
      ["box-sizing", []],
      ["padding-top", ["padding"]],
      ["border-top-style", ["border", "border-top"]],
      ["padding-right", ["padding"]],
      ["border-right-style", ["border", "border-right"]],
      ["padding-bottom", ["padding"]],
      ["border-bottom-style", ["border", "border-bottom"]],
      ["padding-left", ["padding"]],
      ["border-left-style", ["border", "border-left"]],
    ] as const) {
      const reset = values.read(field, aliases, (tokens) => ({ kind: "value", value: cssValueText(tokens) }))
      if (reset.kind !== "value") return "the form control needs authored box sizing, padding, and border evidence"
    }
  }
  const width = value(boxSize(values, "vw"), "fixed width is unresolved")
  if (typeof width === "string") return width
  const height = value(boxSize(values, "vh"), "fixed height is unresolved")
  if (typeof height === "string") return height
  const zIndex = values.read<number>("z-index", [], (tokens) => {
    const raw = cssValueText(tokens)
    if (raw === "auto" || raw === "initial" || raw === "unset") return { kind: "value", value: 0 }
    const index = typedValue("z-index", raw)
    if (index?.type === "integer" && Math.abs(index.value) < 1e9) return { kind: "value", value: index.value }
    return { kind: "unknown", reason: `z-index '${raw}' needs computed stacking evidence` }
  })
  if (zIndex.kind === "unknown") return zIndex.reason
  const layer = zIndex.kind === "value" ? zIndex.value : 0

  const parts: Rectangle[] = []
  for (const w of width)
    for (const h of height) {
      const x = orientedOrigin(values, [w], "vw")
      if (typeof x === "string") return x
      const y = orientedOrigin(values, [h], "vh")
      if (typeof y === "string") return y
      for (const xPart of x)
        for (const yPart of y) {
          if (parts.length >= 32) return "fixed geometry exceeds 32 position and size cases"
          parts.push({ x: xPart, y: yPart, width: w, height: h })
        }
    }

  const background = values.read("background-color", ["background"], readBackgroundColor)
  const ink = values.read("color", [], singleColor)
  const backgroundColor = colorPropertyValue(background, colorPropertyValue(ink, undefined))
  const paint = backgroundColor === undefined ? undefined : parseColor(backgroundColor)
  const clip = values.read("background-clip", ["background"], (tokens, decl) => ({
    kind: "value",
    value:
      decl.property === "background"
        ? tokens.some((token) => ["content-box", "padding-box", "text"].includes(token.value.toLowerCase()))
          ? "inset"
          : "border-box"
        : cssValueText(tokens).toLowerCase(),
  }))
  const hasRadius = ["top-left", "top-right", "bottom-left", "bottom-right", "start-start", "start-end", "end-start", "end-end"].some((corner) => {
    const radius = values.read(`border-${corner}-radius`, ["border-radius"], (tokens) => ({ kind: "value", value: cssValueText(tokens).toLowerCase() }))
    return radius.kind === "unknown" || (radius.kind === "value" && !["0", "0px", "initial", "unset"].includes(radius.value))
  })
  const clipPath = values.read("clip-path", [], (tokens) => ({ kind: "value", value: cssValueText(tokens).toLowerCase() }))
  const opaque =
    paint?.ok === true &&
    paint.value.a.lo >= 1 &&
    paintIssue(values, false, true) === undefined &&
    (clip.kind === "missing" || (clip.kind === "value" && ["border-box", "initial", "unset"].includes(clip.value))) &&
    !hasRadius &&
    (clipPath.kind === "missing" || (clipPath.kind === "value" && ["none", "initial", "unset"].includes(clipPath.value)))
  return { node, kind: "fixed", layer, parts, opaque }
}

const compareBoxes = (target: ViewportBox, overlay: ViewportBox, env: MediaEnvironment): FocusGeometryDecision => {
  const location = {
    document: target.node.file,
    line: target.node.line,
    target: documentElementId(target.node),
    overlay: documentElementId(overlay.node),
    environment: describeMedia(env),
  }
  const constraints: string[] = []
  const unclear = (message: string): FocusGeometryDecision => ({ ...location, constraints, status: "inconclusive", message })
  if (target.parts.length * overlay.parts.length > 128) return unclear("The focus and overlay rectangle product exceeds 128 geometry cases.")
  let checked = 0
  for (const a of target.parts)
    for (const b of overlay.parts) {
      const exprs = [a.x, a.y, a.width, a.height, b.x, b.y, b.width, b.height]
      const at = a.x.expression
      const ay = a.y.expression
      const ar = lAdd(at, a.width.expression)
      const ab = lAdd(ay, a.height.expression)
      const bt = b.x.expression
      const by = b.y.expression
      const br = lAdd(bt, b.width.expression)
      const bb = lAdd(by, b.height.expression)
      const assumptions: LinearConstraint[] = [
        ...viewportConstraints(env),
        ...exprs.flatMap((part) => part.constraints),
        linearConstraint("target_width", a.width.expression, ">", lConst(0)),
        linearConstraint("target_height", a.height.expression, ">", lConst(0)),
        linearConstraint("target_left_in_viewport", at, ">=", lConst(0)),
        linearConstraint("target_top_in_viewport", ay, ">=", lConst(0)),
        linearConstraint("target_right_in_viewport", ar, "<=", lVar("vw")),
        linearConstraint("target_bottom_in_viewport", ab, "<=", lVar("vh")),
      ].map((condition, i) => ({ ...condition, id: `assumption_${i}` }))
      const spec: LinearSpec = {
        name: "fixed_keyboard_focus_available_area",
        logic: "QF_LRA",
        variables: [{ name: "vw" }, { name: "vh" }],
        constraints: assumptions,
        obligations: [
          {
            kind: "or",
            id: "target_has_positive_area_outside_overlay",
            clauses: [
              linearConstraint("left_visible", at, "<", bt),
              linearConstraint("top_visible", ay, "<", by),
              linearConstraint("right_visible", ar, ">", br),
              linearConstraint("bottom_visible", ab, ">", bb),
            ],
          },
        ],
      }
      const result = checkExactLayout(lowerLinearSpec(spec))
      if (result.assumptions.status === "infeasible") continue
      constraints.push(emitLayoutSmt2(spec))
      if (result.assumptions.status === "inconclusive") return unclear(result.assumptions.reason)
      const check = result.checks[0]
      if (check?.status === "refuted") {
        if (!overlay.opaque) return unclear(`Overlay ${location.overlay} can cover the box, but its visible paint is not established.`)
        return {
          ...location,
          constraints,
          status: "refuted",
          witness: check.witness,
          message: `Opaque fixed overlay ${location.overlay} entirely hides focused component ${location.target} at ${formatLinearWitness(check.witness)}.`,
        }
      }
      if (check?.status === "inconclusive") return unclear(check.reason)
      if (check?.status === "proved") checked += 1
    }
  return checked === 0
    ? unclear("No feasible viewport with the complete focused box in view was demonstrated.")
    : {
        ...location,
        constraints,
        status: "proved",
        message: `Focused component ${location.target} has positive visible area outside fixed overlay ${location.overlay} wherever its modeled box is in view.`,
      }
}

export const lowerDocumentFocus = (input: ModelInput, document: CssDocument): DocumentFocusReport => {
  const decisions: FocusGeometryDecision[] = []
  const incomplete: CssIncomplete[] = []
  const issue = (node: DocumentElement, message: string): void => {
    incomplete.push({ rule: "focus", file: node.file, line: node.line, selector: documentElementId(node), message })
  }
  if (!input.rules.some((rule) => rule.declarations.some(({ property }) => property === "position"))) return { decisions, incomplete }
  if (document.issues.length > 0 || input.sheet.issues.length > 0) {
    for (const missing of [...document.issues, ...input.sheet.issues.map(({ message }) => message)]) issue(document.root, missing)
    return { decisions, incomplete }
  }
  if (input.media.exceeded) {
    issue(document.root, "Media conditions exceeded the static focus geometry state limit.")
    return { decisions, incomplete }
  }
  const targets = document.elements.filter(canKeyboardFocus)
  if (targets.length * document.elements.length * input.media.environments.length > Math.min(16_384, input.options.maxStates * 4)) {
    issue(document.root, "Static keyboard focus geometry exceeded the document state limit.")
    return { decisions, incomplete }
  }
  for (const environment of input.media.environments)
    for (const target of targets) {
      if (input.options.signal?.aborted) {
        issue(target, "Static keyboard focus geometry was cancelled.")
        return { decisions, incomplete }
      }
      const targetBox = box(input, document, target, target, environment)
      if (typeof targetBox === "string") {
        issue(target, targetBox)
        continue
      }
      if (targetBox === undefined) continue
      const overlays: ViewportBox[] = []
      for (const node of document.elements) {
        if (node === target) continue
        const overlay = box(input, document, node, target, environment)
        if (typeof overlay === "string") issue(node, overlay)
        else if (overlay !== undefined && (overlay.layer > targetBox.layer || (overlay.layer === targetBox.layer && node.order > target.order))) overlays.push(overlay)
      }
      for (const overlay of overlays) decisions.push(compareBoxes(targetBox, overlay, environment))
      if (overlays.length > 1) issue(target, "Combined coverage by several higher layers requires a rendered occlusion model.")
    }
  return { decisions, incomplete }
}
