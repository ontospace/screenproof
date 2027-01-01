// Rendering-pipeline invalidation lattice and modeled browser effects.
import type { ProofLevel } from "../../../receipt"

/** Rendering pipeline invalidation lattice: Clean < DirtyStyle < DirtyLayout. */
export type PipelineState = "Clean" | "DirtyStyle" | "DirtyLayout"
/** Execution context enclosing a forced synchronous layout read. */
export type ThrashContext = "loop" | "raf" | "useLayoutEffect" | "event-handler" | "function"
export interface LayoutThrashFinding {
  readonly code: "forced-reflow-loop-cycle" | "forced-reflow-hot-path" | "forced-style-recalc-loop"
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly property: string
  readonly stateAtRead: PipelineState
  readonly context: ThrashContext
  readonly loopCarried: boolean
  readonly message: string
  readonly level: ProofLevel
  readonly cycleWitness?: string
}
const STATE_RANK: Readonly<Record<PipelineState, number>> = { Clean: 0, DirtyStyle: 1, DirtyLayout: 2 }
/** Lattice join over `{Clean, DirtyStyle, DirtyLayout}`. */
export const joinPipelineState = (a: PipelineState, b: PipelineState): PipelineState => (STATE_RANK[a] >= STATE_RANK[b] ? a : b)

const LAYOUT_STYLE_PROPS = new Set([
  "width",
  "height",
  "top",
  "left",
  "right",
  "bottom",
  "margin",
  "padding",
  "fontSize",
  "display",
  "borderWidth",
  "gap",
  "rowGap",
  "columnGap",
  "flex",
  "flexBasis",
  "flexGrow",
  "flexShrink",
  "position",
  "float",
  "lineHeight",
  "letterSpacing",
  "minWidth",
  "maxWidth",
  "minHeight",
  "maxHeight",
  "inset",
  "cssText",
])
const LAYOUT_STYLE_PREFIXES = ["margin", "padding", "border", "grid", "inset", "flex"]
export const DOM_MUT_METHODS = new Set(["appendChild", "insertBefore", "removeChild", "replaceChild", "append", "prepend", "replaceChildren"])
export const DOM_MUT_PROPS = new Set(["innerHTML", "outerHTML", "textContent", "innerText"])
export const LAYOUT_READ_PROPS = new Set([
  "offsetWidth",
  "offsetHeight",
  "offsetTop",
  "offsetLeft",
  "offsetParent",
  "clientWidth",
  "clientHeight",
  "clientTop",
  "clientLeft",
  "scrollWidth",
  "scrollHeight",
  "scrollTop",
  "scrollLeft",
])
export const LAYOUT_READ_METHODS = new Set(["getBoundingClientRect", "getClientRects"])

const isLayoutStyleProp = (prop: string): boolean =>
  LAYOUT_STYLE_PROPS.has(prop) ||
  (prop !== "borderColor" &&
    prop !== "borderRadius" &&
    LAYOUT_STYLE_PREFIXES.some((p) => prop.startsWith(p) && prop.length > p.length && prop[p.length] === prop[p.length]?.toUpperCase()))
/** Classify a DOM write expression text into the pipeline state it invalidates. */
export const classifyLayoutWrite = (targetKind: "style" | "class" | "dom", member: string): PipelineState | undefined =>
  targetKind === "style"
    ? isLayoutStyleProp(member)
      ? "DirtyLayout"
      : undefined
    : targetKind === "class"
      ? "DirtyStyle"
      : DOM_MUT_METHODS.has(member) || DOM_MUT_PROPS.has(member)
        ? "DirtyLayout"
        : undefined
/** Classify a DOM read member name into whether it forces layout or style recalculation. */
export const classifyLayoutRead = (member: string): "layout" | "style" | undefined =>
  LAYOUT_READ_PROPS.has(member) || LAYOUT_READ_METHODS.has(member) ? "layout" : member === "getComputedStyle" ? "style" : undefined
