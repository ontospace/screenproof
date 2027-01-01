import type { RuleDiagnostic } from "../../kernel/types"
import { checkHierarchy, type LayoutProofStatus, modelIssue } from "./proof-result"

type FlexDirection = "row" | "row-reverse" | "column" | "column-reverse"
type ReadingFlow = "normal" | "source-order" | "flex-visual" | "flex-flow" | "grid-rows" | "grid-columns" | "grid-order"
const flows = new Set<ReadingFlow>(["normal", "source-order", "flex-visual", "flex-flow", "grid-rows", "grid-columns", "grid-order"])

/** A direct child in one declared focus scope, with physical visual row and column coordinates. */
export interface VisualOrderItem {
  readonly id: string
  readonly domIndex: number
  readonly tabIndex?: number
  readonly visualRow: number
  readonly visualCol: number
  readonly cssOrder?: number
  readonly readingOrder?: number
  readonly flexDirection?: FlexDirection
  readonly gridPlacementExplicit?: boolean
}

export interface VisualFocusOptions {
  readonly readingFlow?: ReadingFlow
  readonly dir?: "ltr" | "rtl"
  readonly containerFlexDirection?: FlexDirection
  readonly containerKind?: "block" | "flex" | "grid"
  readonly readingFlowSupported?: boolean
  readonly wrapReverse?: boolean
}

type Compare = (a: VisualOrderItem, b: VisualOrderItem) => number

const rank = (a: number, b: number): number => (a === b ? 0 : a < b ? -1 : 1)
const documentOrder: Compare = (a, b) => rank(a.domIndex, b.domIndex)
const cssOrder: Compare = (a, b) => rank(a.cssOrder ?? 0, b.cssOrder ?? 0) || documentOrder(a, b)

const documentFocusOrder: Compare = (a, b) => {
  const ta = a.tabIndex ?? 0
  const tb = b.tabIndex ?? 0
  if (ta > 0 && tb > 0) return rank(ta, tb) || documentOrder(a, b)
  if (ta > 0) return -1
  if (tb > 0) return 1
  return documentOrder(a, b)
}

const isColumn = (direction: FlexDirection | undefined): boolean => direction === "column" || direction === "column-reverse"
const isReverse = (direction: FlexDirection | undefined): boolean => direction === "row-reverse" || direction === "column-reverse"

const readingFlowFor = (options: VisualFocusOptions): ReadingFlow => {
  const flow = options.readingFlow ?? "normal"
  if (options.readingFlowSupported === false) return "normal"
  const kind = options.containerKind ?? (options.containerFlexDirection === undefined ? undefined : "flex")
  if (flow.startsWith("flex-") && kind !== undefined && kind !== "flex") return "normal"
  if (flow.startsWith("grid-") && kind !== undefined && kind !== "grid") return "normal"
  return flow
}

const visualComparator = (flow: ReadingFlow, options: VisualFocusOptions): Compare => {
  const colFirst = flow === "grid-columns" || isColumn(options.containerFlexDirection)
  const inlineOrientation = options.dir === "rtl" ? -1 : 1
  return (a, b) => {
    const row = rank(a.visualRow, b.visualRow)
    const column = inlineOrientation * rank(a.visualCol, b.visualCol)
    return colFirst ? column || row : row || column
  }
}

const flexComparator = (options: VisualFocusOptions): Compare => {
  const direction = options.containerFlexDirection ?? "row"
  const column = isColumn(direction)
  const mainOrientation = isReverse(direction) ? -1 : 1
  const crossOrientation = options.wrapReverse === true ? -1 : 1
  const inlineOrientation = options.dir === "rtl" ? -1 : 1
  return (a, b) => {
    const horizontal = inlineOrientation * rank(a.visualCol, b.visualCol)
    const vertical = rank(a.visualRow, b.visualRow)
    const cross = column ? horizontal : vertical
    const main = column ? vertical : horizontal
    return crossOrientation * cross || mainOrientation * main || cssOrder(a, b)
  }
}

const focusComparator = (flow: ReadingFlow, visual: Compare, options: VisualFocusOptions): Compare => {
  if (flow === "normal") return documentFocusOrder
  const selected = {
    "source-order": documentOrder,
    "flex-visual": (a: VisualOrderItem, b: VisualOrderItem) => visual(a, b) || cssOrder(a, b),
    "flex-flow": flexComparator(options),
    "grid-rows": (a: VisualOrderItem, b: VisualOrderItem) => visual(a, b) || cssOrder(a, b),
    "grid-columns": (a: VisualOrderItem, b: VisualOrderItem) => visual(a, b) || cssOrder(a, b),
    "grid-order": cssOrder,
  }[flow]
  // Positive tab indices do not reorder direct children in an active reading flow container.
  return (a, b) => rank(a.readingOrder ?? 0, b.readingOrder ?? 0) || selected(a, b)
}

/** Compare the sequential keyboard order with the declared visual order in one horizontal writing mode. */
export const checkVisualFocusOrder = (
  items: readonly VisualOrderItem[],
  options: VisualFocusOptions = {}
): {
  readonly ok: boolean
  readonly status: LayoutProofStatus
  readonly checkedCount: number
  readonly focusOrder: readonly string[]
  readonly visualOrder: readonly string[]
  readonly diagnostics: readonly RuleDiagnostic[]
} => {
  const ruleId = "screenproof/visual-focus-mismatch"
  const { diagnostics } = checkHierarchy(items, () => undefined, ruleId)
  if (options.readingFlow !== undefined && !flows.has(options.readingFlow)) {
    diagnostics.push(modelIssue(ruleId, "container", `Unsupported reading-flow value '${options.readingFlow}'.`))
  }
  const domIndexes = new Set<number>()
  for (const item of items) {
    if (
      !Number.isFinite(item.visualRow) ||
      !Number.isFinite(item.visualCol) ||
      !Number.isSafeInteger(item.domIndex) ||
      item.domIndex < 0 ||
      !Number.isSafeInteger(item.tabIndex ?? 0) ||
      !Number.isSafeInteger(item.cssOrder ?? 0) ||
      !Number.isSafeInteger(item.readingOrder ?? 0) ||
      domIndexes.has(item.domIndex)
    ) {
      diagnostics.push(modelIssue(ruleId, item.id, "Focus order requires unique nonnegative DOM indexes, finite visual coordinates, and integral order values."))
    }
    domIndexes.add(item.domIndex)
  }
  if (diagnostics.length > 0) return { ok: false, status: "inconclusive", checkedCount: 0, focusOrder: [], visualOrder: [], diagnostics }

  const flow = readingFlowFor(options)
  const compareVisual = visualComparator(flow, options)
  const candidates = items.filter((item) => (item.tabIndex ?? 0) >= 0)
  const focusSorted = [...candidates].sort(focusComparator(flow, compareVisual, options))
  const focusOrder = focusSorted.map(({ id }) => id)
  const visualOrder = [...candidates].sort((a, b) => compareVisual(a, b) || documentOrder(a, b)).map(({ id }) => id)
  const error = (ruleId: string, location: string, message: string, counterexample: string): void => {
    diagnostics.push({ ruleId, location, message, severity: "error", proofLevel: "static-ir-proved", counterexample })
  }
  // An ordered sequence is congruent when no adjacent pair reverses the visual ordering relation.
  for (const [index, item] of focusSorted.entries()) {
    const next = focusSorted[index + 1]
    if (next === undefined || compareVisual(item, next) <= 0) continue
    const witness = `focus: ${item.id} → ${next.id}; visual: ${next.id} → ${item.id}`
    error(ruleId, item.id, `Keyboard focus moves from '${item.id}' to '${next.id}' against their declared visual order.`, witness)
    if (flow === "normal" && isReverse(options.containerFlexDirection)) {
      error(
        "screenproof/visual-order-reverse",
        "container",
        `The model with flex-direction: ${options.containerFlexDirection} reverses this pair's visual and focus order.`,
        witness
      )
    }
    if (flow === "normal") {
      for (const affected of [item, next]) {
        if ((affected.cssOrder ?? 0) !== 0)
          error(
            "screenproof/visual-order-css-order",
            affected.id,
            `Element '${affected.id}' uses CSS order=${affected.cssOrder} in a pair with divergent visual and focus order.`,
            witness
          )
        if (isReverse(affected.flexDirection))
          error("screenproof/visual-order-reverse", affected.id, `Element '${affected.id}' reports reversed flex layout in a pair with divergent visual and focus order.`, witness)
      }
    }
  }
  const checkedCount = Math.max(0, focusSorted.length - 1)
  const status = diagnostics.length > 0 ? "refuted" : checkedCount > 0 ? "proved" : "not-applicable"
  return { ok: status !== "refuted", status, checkedCount, focusOrder, visualOrder, diagnostics }
}
