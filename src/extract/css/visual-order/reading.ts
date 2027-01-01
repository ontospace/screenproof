import { documentElementId, within, type DocumentElement } from "../document"
import type { LayoutBox } from "../reflow/flow"
import type { Rect } from "../reflow/box-model"
import { LayoutUnsupported, minus, scale, type Dimension } from "../reflow/geometry"
import { cssWide, invalid, unset, unknown, valueOf } from "../cascade"
import { cssText, cssWords } from "../syntax"
import { edgeX, edgeY } from "./decision"
import { orderProperty, readingFlows, type ReadingFlow } from "./styles"
import { usefulRect, type Trace } from "./trace"

const controls = new Set(["button", "input", "select", "textarea"])
const isEditable = (node: DocumentElement): boolean =>
  ["", "true", "plaintext-only"].includes(node.attributes.get("contenteditable")?.toLowerCase() ?? "") && node.attributes.has("contenteditable")

const htmlInteger = (raw: string | undefined): number | undefined => {
  const text = raw?.trim() ?? ""
  let i = text.startsWith("-") || text.startsWith("+") ? 1 : 0
  const begin = i
  while (i < text.length && text[i]! >= "0" && text[i]! <= "9") i++
  return i === begin ? undefined : Math.max(-32768, Math.min(32767, Number(text.slice(0, i))))
}

const parentSome = (node: DocumentElement, inspect: (current: DocumentElement) => boolean): boolean => {
  for (let current = node.parent; current !== undefined; current = current.parent) if (inspect(current)) return true
  return false
}

const inert = (node: DocumentElement): boolean => node.attributes.has("inert") || parentSome(node, (owner) => owner.attributes.has("inert"))

const disabled = (node: DocumentElement): boolean => {
  if (!controls.has(node.tag)) return false
  if (node.attributes.has("disabled")) return true
  return parentSome(node, (owner) => {
    if (owner.tag !== "fieldset" || !owner.attributes.has("disabled")) return false
    const legend = owner.children.find((child) => child.tag === "legend")
    return legend === undefined || !within(legend, node)
  })
}

const tabRank = (node: DocumentElement): number | undefined => {
  if (inert(node) || disabled(node) || (node.tag === "input" && node.attributes.get("type")?.toLowerCase() === "hidden")) return undefined
  const explicit = htmlInteger(node.attributes.get("tabindex"))
  if (explicit !== undefined) return explicit
  if (controls.has(node.tag) || (node.tag === "a" && node.attributes.has("href")) || (isEditable(node) && !parentSome(node, isEditable))) return 0
  return undefined
}

export const potentialFocus = (node: DocumentElement): boolean => tabRank(node) !== undefined

const radioGroup = (node: DocumentElement): string | undefined => {
  const name = node.attributes.get("name")
  if (node.tag !== "input" || node.attributes.get("type")?.toLowerCase() !== "radio" || !name) return undefined
  const owner = node.attributes.get("form")
  if (owner !== undefined) return `${name}:form-id:${owner}`
  for (let parent = node.parent; parent !== undefined; parent = parent.parent) {
    if (parent.tag === "form") return `${name}:${parent.attributes.has("id") ? `form-id:${parent.attributes.get("id")}` : parent.order}`
  }
  return `${name}:document`
}

interface FocusTarget {
  readonly node: DocumentElement
  readonly tab: number
}
interface Item {
  readonly node: DocumentElement
  readonly box: LayoutBox | undefined
  readonly rect: Rect
  readonly reads: boolean
  readonly focus: readonly FocusTarget[]
}
interface Inversion {
  readonly mode: "reading" | "keyboard"
  readonly first: Item
  readonly second: Item
  readonly actual: readonly Item[]
  readonly visual: readonly Item[]
}
export interface ReadingDecision {
  readonly scope: DocumentElement
  readonly direction: "ltr" | "rtl"
  readonly flow: ReadingFlow
  readonly checked: number
  readonly inversions: readonly Inversion[]
}

type Compare = (a: Item, b: Item) => number
const dom: Compare = (a, b) => a.node.order - b.node.order
const orderTab = (a: FocusTarget, b: FocusTarget): number =>
  (a.tab > 0 ? a.tab : Infinity) === (b.tab > 0 ? b.tab : Infinity) ? a.node.order - b.node.order : a.tab <= 0 ? 1 : b.tab <= 0 ? -1 : a.tab - b.tab

const unionRect = (trace: Trace, rects: readonly Rect[]): Rect | undefined => {
  const first = rects[0]
  if (first === undefined) return undefined
  const g = trace.geometry
  let left = first.x
  let top = first.y
  let right = edgeX(first)
  let bottom = edgeY(first)
  for (const rect of rects.slice(1)) {
    left = g.min(left, rect.x)
    top = g.min(top, rect.y)
    right = g.max(right, edgeX(rect))
    bottom = g.max(bottom, edgeY(rect))
  }
  return { x: left, y: top, width: minus(right, left), height: minus(bottom, top) }
}

const shown = (trace: Trace, node: DocumentElement): boolean => {
  if (trace.styles.display(node) === "none" || !trace.styles.text(node).visibility) return false
  return !parentSome(node, (owner) => trace.styles.display(owner) === "none")
}

const isAriaHidden = (node: DocumentElement): boolean =>
  node.attributes.get("aria-hidden")?.toLowerCase() === "true" || parentSome(node, (owner) => owner.attributes.get("aria-hidden")?.toLowerCase() === "true")

const focusTargets = (trace: Trace): readonly FocusTarget[] => {
  const all: FocusTarget[] = []
  const groups = new Map<string, FocusTarget[]>()
  for (const node of trace.document.elements) {
    const tab = tabRank(node)
    if (tab === undefined || tab < 0 || !shown(trace, node)) continue
    usefulRect(trace, node)
    const group = radioGroup(node)
    if (group === undefined) all.push({ node, tab })
    else {
      const neighbors = groups.get(group) ?? []
      neighbors.push({ node, tab })
      groups.set(group, neighbors)
    }
  }
  for (const group of groups.values()) all.push(group.findLast(({ node }) => node.attributes.has("checked")) ?? group[0]!)
  return all.sort(orderTab)
}

const modeFor = (trace: Trace, node: DocumentElement, supported: boolean, mask: string): ReadingFlow => {
  if (!supported) return "normal"
  const resolve = (node: DocumentElement): ReadingFlow => {
    const selected = trace.styles.styles(node).read<ReadingFlow | "inherit">("reading-flow", [], (tokens) => {
      const wide = cssWide(tokens)
      if (wide === "inherit") return valueOf("inherit")
      if (wide === "initial" || wide === "unset" || wide === "revert") return unset
      if (wide !== undefined) return unknown(`CSS reading-flow '${wide}' needs an additional cascade origin.`)
      const mode = cssText(tokens).toLowerCase()
      return readingFlows.some((flow) => flow === mode) ? valueOf(mode as ReadingFlow) : invalid
    })
    const value = trace.styles.get(node, selected, "normal")
    return value === "inherit" ? (node.parent === undefined ? "normal" : resolve(node.parent)) : value
  }
  const value = resolve(node)
  if (value.startsWith("flex-") && !mask.endsWith("flex")) return "normal"
  if (value.startsWith("grid-") && !mask.endsWith("grid")) return "normal"
  return value
}

const flexMode = (trace: Trace, node: DocumentElement, query: "direction" | "wrap"): string => {
  const initial = query === "direction" ? "row" : "nowrap"
  const terms = query === "direction" ? ["row", "row-reverse", "column", "column-reverse"] : ["nowrap", "wrap", "wrap-reverse"]
  const value = trace.styles.styles(node).read(`flex-${query}`, ["flex-flow"], (tokens, declaration) => {
    const wide = cssWide(tokens)
    if (wide === "initial" || wide === "unset" || wide === "revert") return unset
    if (wide !== undefined) return unknown(`Flex ${query} '${wide}' needs the parent cascade.`)
    const words = cssWords(tokens).map((word) => cssText(word).toLowerCase())
    const result = words.find((word) => terms.includes(word))
    return result !== undefined ? valueOf(result) : declaration.property === "flex-flow" ? unset : invalid
  })
  return trace.styles.get(node, value, initial)
}

const physical = (trace: Trace, a: Dimension, b: Dimension): number => {
  trace.geometry.spend()
  if (trace.geometry.lessThan(a, b)) return -1
  if (trace.geometry.lessThan(b, a)) return 1
  return 0
}

const logicalInline = (box: LayoutBox, rect: Rect): Dimension => (box.style.direction === "ltr" ? rect.x : scale(-1, edgeX(rect)))

const visualComparator = (trace: Trace, box: LayoutBox, flow: ReadingFlow): Compare => {
  const { display, node } = box.style
  const flex = display.endsWith("flex")
  const column = flex && flexMode(trace, node, "direction").startsWith("column")
  const inline = (a: Item, b: Item): number => physical(trace, logicalInline(box, a.rect), logicalInline(box, b.rect))
  const block = (a: Item, b: Item): number => physical(trace, a.rect.y, b.rect.y)
  return (first, second) => {
    const a = first.box
    const b = second.box
    if (a?.grid !== undefined && b?.grid !== undefined) {
      if (flow === "grid-columns") return a.grid.column === b.grid.column ? block(first, second) || inline(first, second) : inline(first, second) || block(first, second)
      return a.grid.row === b.grid.row ? inline(first, second) || block(first, second) : block(first, second) || inline(first, second)
    }
    if (flex && a?.line !== undefined && b?.line !== undefined) {
      const sameLine = a.line === b.line
      const blockFirst = sameLine ? column : !column
      return blockFirst ? block(first, second) || inline(first, second) : inline(first, second) || block(first, second)
    }
    return block(first, second) || inline(first, second)
  }
}

/** CSS reading-flow consumes ordered flex lines and grid placements. Relative
 * insets move the corresponding painted boxes without rewriting those orders. */
const browserComparator = (trace: Trace, scope: LayoutBox, flow: ReadingFlow, cssOrder: Compare): Compare => {
  if (flow === "flex-visual") {
    const main = flexMode(trace, scope.node, "direction").endsWith("-reverse") ? -1 : 1
    const cross = flexMode(trace, scope.node, "wrap") === "wrap-reverse" ? -1 : 1
    return (a, b) => {
      if (a.box?.line === undefined || b.box?.line === undefined)
        throw new LayoutUnsupported(scope.node, "Visual flex reading order needs actual flex-line membership for each reading item.")
      return cross * (a.box.line - b.box.line) || main * cssOrder(a, b)
    }
  }
  if (flow === "grid-rows" || flow === "grid-columns")
    return (a, b) => {
      if (a.box?.grid === undefined || b.box?.grid === undefined) throw new LayoutUnsupported(scope.node, "Grid reading order needs actual track placement for each reading item.")
      const row = a.box.grid.row - b.box.grid.row
      const column = a.box.grid.column - b.box.grid.column
      return (flow === "grid-columns" ? column || row : row || column) || cssOrder(a, b)
    }
  return flow === "flex-flow" || flow === "grid-order" ? cssOrder : dom
}

const readable = (trace: Trace, node: DocumentElement): boolean =>
  !isAriaHidden(node) &&
  !inert(node) &&
  shown(trace, node) &&
  (node.attributes.has("aria-label") ||
    node.attributes.has("aria-labelledby") ||
    Boolean(node.attributes.get("alt")) ||
    potentialFocus(node) ||
    trace.scene?.text.some((part) => part.node === node && part.value.trim().length > 0) === true)

const itemsIn = (trace: Trace, scope: LayoutBox, targets: readonly FocusTarget[], supported: boolean): readonly Item[] => {
  const items: Item[] = []
  const children = (node: DocumentElement): void => {
    for (const child of node.children) {
      const display = trace.styles.display(child)
      if (display === "none") continue
      if (display === "contents") {
        usefulRect(trace, child)
        if (supported && modeFor(trace, child, supported, display) !== "normal")
          throw new LayoutUnsupported(child, "A CSS reading-flow scope on display:contents needs flattened browser navigation.")
        children(child)
        continue
      }
      const box = trace.boxes.get(child)
      const text = trace.scene?.text.filter((part) => within(child, part.node) && shown(trace, part.node)) ?? []
      const nested = trace.document.elements.filter((node) => within(child, node))
      const reads = nested.some((node) => readable(trace, node))
      const focus = targets.filter(({ node }) => within(child, node))
      if (!reads && focus.length === 0) continue
      const rect =
        box?.outer ??
        unionRect(
          trace,
          text.map(({ rect }) => rect)
        )
      if (rect === undefined) throw new LayoutUnsupported(child, "A readable or keyboard-focusable child needs its rendered inline fragments.")
      items.push({ node: child, box, rect, reads, focus })
    }
  }
  children(scope.node)
  return items
}

const compareSequences = (actual: readonly Item[], visual: readonly Item[], compare: Compare, mode: Inversion["mode"]): Inversion[] => {
  const inversions: Inversion[] = []
  for (let i = 1; i < actual.length; i++) {
    const first = actual[i - 1]!
    const second = actual[i]!
    if (first !== second && compare(first, second) > 0) inversions.push({ mode, first, second, actual, visual })
  }
  return inversions
}

const scopeMember = (target: FocusTarget, scope: DocumentElement, owners: ReadonlySet<DocumentElement>): FocusTarget => {
  let current = target.node
  let result = target
  while (current !== scope) {
    if (owners.has(current)) result = { node: current, tab: Math.max(0, tabRank(current) ?? 0) }
    if (current.parent === undefined) break
    current = current.parent
  }
  return result
}

export const readingOrder = (trace: Trace, supported: boolean): readonly ReadingDecision[] => {
  const targets = focusTargets(trace)
  const decisions: ReadingDecision[] = []
  const boxes = trace.scene?.boxes ?? []
  const flows = new Map(boxes.map((box) => [box.node, modeFor(trace, box.node, supported, box.style.display)]))
  const owners = new Set([...flows].flatMap(([node, flow]) => (flow === "normal" ? [] : [node])))
  for (const scope of boxes) {
    if (scope.node.children.length < 2 && trace.styles.display(scope.node.children[0] ?? scope.node) !== "contents") continue
    const flow = flows.get(scope.node)!
    const items = itemsIn(trace, scope, targets, supported)
    if (items.length < 2) continue
    const compare = visualComparator(trace, scope, flow)
    const grid = scope.style.display.endsWith("grid")
    const flex = scope.style.display.endsWith("flex")
    const css = new Map(items.map((item) => [item, grid || flex ? orderProperty(trace.styles.styles, item.node, "order") : 0]))
    const rank = new Map(
      items.map((item) => [item, flow === "normal" || (!grid && !flex && item.box === undefined) ? 0 : orderProperty(trace.styles.styles, item.node, "reading-order")])
    )
    const base = browserComparator(trace, scope, flow, (a, b) => css.get(a)! - css.get(b)! || dom(a, b))
    const actual = (a: Item, b: Item): number => rank.get(a)! - rank.get(b)! || base(a, b)
    const readable = items.filter(({ reads }) => reads)
    const reading = [...readable].sort(actual)
    const focus = items.filter((item) => item.focus.length > 0)
    const byTarget = new Map(focus.flatMap((item) => item.focus.map(({ node }) => [node, item] as const)))
    const keyboard =
      flow === "normal"
        ? targets
            .filter(({ node }) => byTarget.has(node))
            .map((target) => ({ target, member: scopeMember(target, scope.node, owners) }))
            .sort((a, b) => orderTab(a.member, b.member))
            .map(({ target }) => byTarget.get(target.node)!)
        : [...focus].sort(actual)
    const visualReading = [...readable].sort((a, b) => compare(a, b) || dom(a, b))
    const visualFocus = [...focus].sort((a, b) => compare(a, b) || dom(a, b))
    const checked = Math.max(0, reading.length - 1) + Math.max(0, keyboard.length - 1)
    if (checked === 0) continue
    decisions.push({
      scope: scope.node,
      direction: scope.style.direction,
      flow,
      checked,
      inversions: [...compareSequences(reading, visualReading, compare, "reading"), ...compareSequences(keyboard, visualFocus, compare, "keyboard")],
    })
  }
  return decisions
}

export const itemName = (item: Item): string => documentElementId(item.node)
