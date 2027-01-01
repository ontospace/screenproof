import { lConst, type LinearSpec } from "../../../check/layout/constraints"
import { documentElementId, type CssDocument, type DocumentElement } from "../document"
import type { MediaEnvironment } from "../media"
import { sizeAttribute } from "../reflow/box-model"
import { layoutDocument, type LayoutBox, type LayoutScene } from "../reflow/flow"
import { exploreGeometry, LayoutUnsupported, type Budget, type Geometry } from "../reflow/geometry"
import { ElementStyles } from "../reflow/styles"
import type { CssSite } from "../syntax"
import { gridFlow } from "./grid"
import { intrinsicFor, type MediaInput } from "./media"
import { valuesFor, type InteractionState, type StyleSource } from "./styles"

export interface Trace {
  readonly document: CssDocument
  readonly environment: MediaEnvironment
  readonly interaction: InteractionState
  readonly mask: bigint
  readonly geometry: Geometry
  readonly styles: ElementStyles
  readonly scene: LayoutScene | undefined
  readonly boxes: ReadonlyMap<DocumentElement, LayoutBox>
}

export interface TraceResult<T> {
  readonly value: T
  readonly trace: Trace
  readonly spec: LinearSpec
}

export type Incomplete = (site: CssSite, reason: string) => void

export const traceLayout = <T>(
  document: CssDocument,
  source: StyleSource,
  environment: MediaEnvironment,
  interaction: InteractionState,
  media: readonly MediaInput[],
  mask: bigint,
  budget: Budget,
  evaluate: (trace: Trace) => T,
  incomplete: Incomplete
): readonly TraceResult<T>[] => {
  const results: TraceResult<T>[] = []
  const site = document.root
  exploreGeometry(
    site,
    environment,
    budget,
    undefined,
    (geometry) => {
      const values = valuesFor(document, source, environment, interaction)
      const styles = new ElementStyles(geometry, values)
      const intrinsic = new Map(intrinsicFor(geometry, media, mask))
      for (const canvas of document.elements.filter(({ tag }) => tag === "canvas")) {
        const width = sizeAttribute(canvas, "width") ?? 300
        const height = sizeAttribute(canvas, "height") ?? 150
        intrinsic.set(canvas, { width: lConst(width), height: lConst(height), ...(width > 0 && height > 0 ? { ratio: { width, height } } : {}) })
      }
      const scene = layoutDocument(document, styles, { intrinsicMedia: intrinsic, grid: gridFlow })
      const boxes = new Map((scene?.boxes ?? []).map((box) => [box.node, box]))
      const trace = { document, environment, interaction, mask, geometry, styles, scene, boxes }
      return { trace, value: evaluate(trace) }
    },
    ({ trace, value }, geometry) => results.push({ trace, value, spec: geometry.spec }),
    incomplete
  )
  return results
}

export const checkedState = (trace: Trace): string | undefined => {
  const { interaction, document, boxes } = trace
  if (interaction.focused !== undefined) {
    const target = document.elements.find((node) => node.order === interaction.focused)
    const focused = target !== undefined && (boxes.has(target) || trace.scene?.text.some(({ node }) => node === target) === true)
    if (!focused) return "The focused target loses its rendered box in this CSS state. A browser focus transition is needed."
    if (target !== undefined && !trace.styles.text(target).visibility) return "The focus state hides its target and needs a browser focus-transition check."
  }
  if (interaction.hovered !== undefined) return "The counterexample needs a browser hit test for the modeled pointer target."
  return undefined
}

export const reportState = (trace: Trace): Readonly<Record<string, unknown>> => {
  const { interaction, document } = trace
  const node = (order: number | undefined): string | undefined =>
    order === undefined ? undefined : documentElementId(document.elements.find((element) => element.order === order)!)
  const inputs = "inputs" in document ? document.inputs : undefined
  return {
    media: trace.environment,
    focused: node(interaction.focused),
    hovered: node(interaction.hovered),
    pressed: node(interaction.pressed),
    focusVisible: interaction.focusVisible,
    inputs,
  }
}

export const usefulRect = (trace: Trace, node: DocumentElement): void => {
  if (trace.styles.display(node) === "contents" && (node.attributes.has("tabindex") || node.attributes.has("contenteditable")))
    throw new LayoutUnsupported(node, "Focusable display:contents needs the browser's flattened focus navigation semantics.")
}
