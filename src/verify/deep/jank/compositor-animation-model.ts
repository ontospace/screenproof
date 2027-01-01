// Compositor property lattice, event-loop scroll-blocking statechart, and Z3 QF_LRA budget model helpers.
import { verifyStatechart, verifyTemporalProperties, type Statechart } from "../../../check/statechart/index"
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

export interface CompositorMetrics {
  layoutProps: number
  paintProps: number
  universalGpu: number
  listGpu: number
  hasAnimCue: boolean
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

export const makeScrollChart = (eventName: string, passive: boolean, prevents: boolean): { violated: boolean; witness?: string } => {
  const states = passive
    ? ["scrolling", "compositor_scroll_immediate"]
    : ["scrolling", "dispatch_listener", "wait_main_thread", prevents ? "scroll_prevented_jank" : "compositor_blocked"]
  const events = passive ? ["wheel_or_touch"] : ["dispatch", "await_js", "frame_miss"]
  const bad = prevents ? "scroll_prevented_jank" : "compositor_blocked"
  const chart: Statechart = {
    id: `scroll-${eventName}`,
    initial: "scrolling",
    nodes: states.map((s, idx) => ({ id: s, kind: "atomic" as const, tags: s === bad ? ["bad"] : ["safe"], ...(idx === states.length - 1 ? { isTerminal: true } : {}) })),
    transitions: events.map((ev, idx) => ({ id: `t${idx}`, from: states[idx]!, to: states[idx + 1]!, event: ev, kind: "normal" as const })),
  }
  verifyStatechart(chart)
  const res = verifyTemporalProperties(chart, [{ kind: "always", id: "scroll-unblocked", tag: "safe" }])
  const f = res.findings[0]
  if (f === undefined || f.ok) return { violated: false }
  return { violated: true, witness: (f.counterexample ?? []).map((s) => s.replaceAll("_", " ")).join(" -> ") }
}

export const parseSmtReal = (model: string | undefined, name: string): number | undefined => {
  if (model === undefined) return undefined
  const re = new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Real\\s+([^)]+|\\(/\\s+[\\d.]+\\s+[\\d.]+\\))\\)`)
  const m = re.exec(model)
  if (m === null || m[1] === undefined) return undefined
  const raw = m[1].trim()
  const div = /\(\/\s+([\d.]+)\s+([\d.]+)\)/.exec(raw)
  if (div !== null) return Number(div[1]) / Number(div[2])
  const val = Number(raw)
  return Number.isFinite(val) ? val : undefined
}

export const buildCompositorSmtQuery = (m: CompositorMetrics): string => {
  const layoutCost = (m.layoutProps * 4.5 + (m.layoutProps > 0 ? 12.5 : 0)).toFixed(2)
  const paintCost = (m.paintProps * 2.2).toFixed(2)
  const layerRate = (m.universalGpu * 1.2 + m.listGpu * 0.6).toFixed(2)
  const frameRate = (m.universalGpu * 0.08 + m.listGpu * 0.04).toFixed(2)
  return [
    "(set-logic QF_LRA)",
    "(declare-const vw Real)",
    "(declare-const vh Real)",
    "(declare-const n_items Real)",
    "(declare-const frame_ms Real)",
    "(declare-const vram_mb Real)",
    "(assert (and (>= vw 320.0) (<= vw 3840.0)))",
    "(assert (and (>= vh 480.0) (<= vh 2160.0)))",
    "(assert (and (>= n_items 1.0) (<= n_items 500.0)))",
    `(assert (= frame_ms (+ 0.8 ${layoutCost} ${paintCost} (* ${frameRate} n_items))))`,
    `(assert (= vram_mb (* ${layerRate} n_items)))`,
    "(assert (or (> frame_ms 16.67) (> vram_mb 256.0)))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
}

export const attachSmtWitness = (findings: CompositorFinding[], witness: string): CompositorFinding[] =>
  findings.map((f) => {
    // Only GPU layer budget claims are Z3-derived; CSS property table lookups stay static-ir-proved.
    const isBudget = f.code === "gpu-layer-explosion"
    return isBudget ? { ...f, level: "smt-proved", witness } : f
  })
