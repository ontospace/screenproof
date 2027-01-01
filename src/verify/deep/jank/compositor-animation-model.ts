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

const COMPOSITOR_ONLY = new Set(["transform", "opacity", "filter", "clip-path", "translate", "scale", "rotate"])
const PAINT_TRIGGERING = new Set(["background", "background-color", "color", "box-shadow", "border-color", "border-radius", "outline", "text-shadow"])
const LAYOUT_TRIGGERING = new Set([
  "width",
  "height",
  "top",
  "left",
  "right",
  "bottom",
  "margin",
  "margin-top",
  "margin-right",
  "margin-bottom",
  "margin-left",
  "padding",
  "padding-top",
  "padding-right",
  "padding-bottom",
  "padding-left",
  "font-size",
  "gap",
  "row-gap",
  "column-gap",
  "border-width",
  "flex",
  "flex-basis",
  "flex-grow",
  "flex-shrink",
])

const toKebab = (raw: string): string =>
  raw
    .trim()
    .replace(/([a-z0-9])([A-Z])/g, "$1-$2")
    .toLowerCase()

/** Classify a CSS or DOM style property name against the compositor property lattice. */
export const classifyCompositorProperty = (prop: string): CompositorTier | "unknown" => {
  const k = toKebab(prop)
  if (COMPOSITOR_ONLY.has(k)) return "CompositorOnly"
  if (PAINT_TRIGGERING.has(k)) return "PaintTriggering"
  return LAYOUT_TRIGGERING.has(k) || k.startsWith("grid-") ? "LayoutTriggering" : "unknown"
}
