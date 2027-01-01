import type { ProofLevel } from "../../../receipt"

export type CompositorTier = "CompositorOnly" | "PaintTriggering" | "LayoutTriggering"
export type CompositorFindingCode =
  | "layout-triggering-animation"
  | "paint-triggering-animation"
  | "transition-all"
  | "gpu-layer-explosion"
  | "non-passive-scroll-listener"
  | "scroll-blocking-prevent-default"

export interface CompositorFinding {
  readonly code: CompositorFindingCode
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly property: string
  readonly tier?: CompositorTier
  readonly message: string
  readonly level: ProofLevel
  readonly witness?: string
}

const COMPOSITOR_ONLY = new Set(["transform", "opacity", "filter", "backdrop-filter", "clip-path", "translate", "scale", "rotate"])
const PAINT_TRIGGERING = new Set([
  "accent-color",
  "background",
  "background-blend-mode",
  "background-clip",
  "background-color",
  "background-image",
  "background-origin",
  "background-position",
  "background-position-x",
  "background-position-y",
  "background-size",
  "border-radius",
  "box-shadow",
  "caret-color",
  "clip",
  "color",
  "column-rule-color",
  "fill",
  "fill-opacity",
  "mask",
  "mask-image",
  "mask-position",
  "mask-size",
  "mix-blend-mode",
  "object-position",
  "outline",
  "outline-color",
  "outline-offset",
  "outline-width",
  "stop-color",
  "stop-opacity",
  "stroke",
  "stroke-dasharray",
  "stroke-dashoffset",
  "stroke-opacity",
  "stroke-width",
  "text-decoration",
  "text-decoration-color",
  "text-decoration-thickness",
  "text-emphasis-color",
  "text-shadow",
  "text-underline-offset",
  "visibility",
  "z-index",
])
const LAYOUT_TRIGGERING = new Set([
  "aspect-ratio",
  "block-size",
  "border",
  "border-spacing",
  "border-width",
  "bottom",
  "column-count",
  "column-gap",
  "column-width",
  "columns",
  "flex",
  "flex-basis",
  "flex-grow",
  "flex-shrink",
  "font",
  "font-size",
  "font-size-adjust",
  "font-stretch",
  "font-variation-settings",
  "font-weight",
  "gap",
  "height",
  "inline-size",
  "inset",
  "left",
  "letter-spacing",
  "line-height",
  "margin",
  "order",
  "padding",
  "right",
  "row-gap",
  "shape-margin",
  "shape-outside",
  "tab-size",
  "text-indent",
  "top",
  "vertical-align",
  "width",
  "word-spacing",
])
const BOX_SIDES = "(?:top|right|bottom|left|block|inline|block-start|block-end|inline-start|inline-end)"
const LAYOUT_SIDES = new RegExp(`^(?:(?:margin|padding|inset)-${BOX_SIDES}|border-${BOX_SIDES}(?:-width)?|(?:min|max)-(?:width|height|inline-size|block-size))$`)
const PAINT_SIDES = new RegExp(`^border(?:-${BOX_SIDES})?-(?:color|(?:top|bottom|start|end)-(?:left|right|start|end)-radius)$`)

/** These properties change at one instant, so an animation does no work in each frame. */
const DISCRETE = new Set(["display", "overlay", "content-visibility", "position", "float", "clear", "pointer-events", "cursor", "user-select", "will-change"])
export const isDiscreteProperty = (property: string): boolean => DISCRETE.has(property)

const toKebab = (raw: string): string =>
  raw
    .trim()
    .replace(/([a-z0-9])([A-Z])/g, "$1-$2")
    .toLowerCase()

/** Classify a CSS or DOM style property name against the compositor property lattice. */
export const classifyCompositorProperty = (prop: string): CompositorTier | "unknown" => {
  const k = toKebab(prop)
  if (COMPOSITOR_ONLY.has(k)) return "CompositorOnly"
  if (PAINT_TRIGGERING.has(k) || PAINT_SIDES.test(k)) return "PaintTriggering"
  return LAYOUT_TRIGGERING.has(k) || LAYOUT_SIDES.test(k) || k.startsWith("grid-") ? "LayoutTriggering" : "unknown"
}
