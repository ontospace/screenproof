import { linearConstraint, type LinearConstraint } from "../../../check/layout/constraints"
import { documentElementId, type CssDocument, type DocumentElement } from "../document"
import type { Overflow, ElementStyles } from "./styles"
import type { Rect } from "./box-model"
import type { LayoutBox, LayoutScene, LayoutText } from "./flow"
import { minus, plus, zero, type Dimension } from "./geometry"
import { controlType, criticalField } from "./source"

export const expansionRule = "a11y/text-expansion"
export const reflowRule = "a11y/reflow"
export const criticalRule = "compliance/critical-field-non-clipping"
export const reflowRuleIds = [expansionRule, reflowRule, criticalRule] as const
export type ReflowRule = (typeof reflowRuleIds)[number]

interface Region {
  readonly area: Rect
  readonly x: Overflow
  readonly y: Overflow
  readonly direction: "ltr" | "rtl"
  readonly name: string
  readonly box?: LayoutBox
  readonly viewport?: true
  readonly containsHorizontal?: true
}

export interface LayoutSite {
  readonly node: DocumentElement
  readonly subject: string
}

export interface ClipGoal {
  readonly atom: LinearConstraint
  readonly site: LayoutSite
  readonly category: "horizontal overflow" | "horizontal clipping" | "vertical clipping" | "line clamping" | "ellipsis"
  readonly container: string
  readonly value?: string
}

export interface DocumentObligations {
  readonly goals: readonly ClipGoal[]
}

export const subjectName = (node: DocumentElement): string => (node.attributes.has("id") ? documentElementId(node) : `<${node.tag}> element ${node.order}`)

const isScroll = (overflow: Overflow): boolean => overflow === "auto" || overflow === "scroll"
const isClip = (overflow: Overflow): boolean => overflow === "hidden" || overflow === "clip"
const inlineEnd = (rect: Rect): Dimension => plus(rect.x, rect.width)
const blockEnd = (rect: Rect): Dimension => plus(rect.y, rect.height)

const nearestControl = (node: DocumentElement): DocumentElement | undefined => {
  for (let current: DocumentElement | undefined = node; current !== undefined; current = current.parent) if (controlType(current)) return current
  return undefined
}

const localRegion = (box: LayoutBox): Region => {
  const { padding, style } = box
  const clip = style.clipMargin
  const dx = style.overflowX === "clip" ? clip : zero
  const dy = style.overflowY === "clip" ? clip : zero
  return {
    area: { x: minus(padding.x, dx), y: minus(padding.y, dy), width: plus(plus(padding.width, dx), dx), height: plus(plus(padding.height, dy), dy) },
    x: style.overflowX,
    y: style.overflowY,
    name: subjectName(box.node),
    box,
    direction: style.direction,
  }
}

const documentOverflows = (document: CssDocument, scene: LayoutScene, styles: ElementStyles) => {
  const root = scene.root
  const body = scene.boxes.find((box) => box.node === document.body)
  const viewportBody = body !== undefined && root.style.overflowX === "visible" && root.style.overflowY === "visible" && body.style.display !== "contents"
  const owner = viewportBody ? body : root
  const viewport: Region = {
    area: { x: zero, y: zero, width: styles.g.vw, height: styles.g.vh },
    x: owner.style.overflowX === "visible" ? "auto" : owner.style.overflowX,
    y: owner.style.overflowY === "visible" ? "auto" : owner.style.overflowY,
    // Propagation of base direction from an HTML body follows the root direction.
    direction: root.style.direction,
    name: "the viewport",
    viewport: true,
  }
  const chain = (frame: LayoutBox | undefined): Region[] => {
    const ancestors: Region[] = []
    let fixed = false
    for (let parent = frame; parent !== undefined; parent = parent.parent) {
      if (parent !== root && !(viewportBody && parent === body)) ancestors.push(localRegion(parent))
      if (parent.viewportFixed) {
        fixed = true
        break
      }
    }
    return [...ancestors, fixed ? { ...viewport, x: "clip", y: "clip" } : viewport]
  }
  return { viewport, chain }
}

export const buildObligations = (document: CssDocument, scene: LayoutScene, styles: ElementStyles, rule: ReflowRule, vertical: boolean): DocumentObligations => {
  const { viewport, chain } = documentOverflows(document, scene, styles)
  const goals: ClipGoal[] = []
  const sites = new Map<DocumentElement, LayoutSite>()
  const siteFor = (node: DocumentElement): LayoutSite => {
    const prior = sites.get(node)
    if (prior !== undefined) return prior
    const next = { node, subject: subjectName(node) }
    sites.set(node, next)
    return next
  }

  const add = (site: LayoutSite, category: ClipGoal["category"], container: string, lhs: Dimension, op: "<=" | ">=", rhs: Dimension, value?: string): void => {
    const atom = linearConstraint(`site_${site.node.order}_edge_${goals.length}`, lhs, op, rhs, `${site.subject} ${category} at ${container}`)
    goals.push({ atom, site, category, container, ...(value === undefined ? {} : { value }) })
  }

  const check = (node: DocumentElement, area: Rect, regions: readonly Region[], control: boolean, value?: string): void => {
    const site = siteFor(node)
    for (const region of regions) {
      const root = region.viewport === true
      if (root && rule === reflowRule && region.containsHorizontal !== true) {
        add(site, "horizontal overflow", region.name, area.x, ">=", region.area.x, value)
        add(site, "horizontal overflow", region.name, inlineEnd(area), "<=", inlineEnd(region.area), value)
      } else if (rule !== reflowRule || control) {
        if (isClip(region.x)) {
          add(site, "horizontal clipping", region.name, area.x, ">=", region.area.x, value)
          add(site, "horizontal clipping", region.name, inlineEnd(area), "<=", inlineEnd(region.area), value)
        } else if (isScroll(region.x)) {
          if (region.direction === "ltr") add(site, "horizontal clipping", region.name, area.x, ">=", region.area.x, value)
          else add(site, "horizontal clipping", region.name, inlineEnd(area), "<=", inlineEnd(region.area), value)
        }
      }
      if (vertical && (rule !== reflowRule || control)) {
        if (isClip(region.y) || isScroll(region.y)) add(site, "vertical clipping", region.name, area.y, ">=", region.area.y, value)
        if (isClip(region.y)) add(site, "vertical clipping", region.name, blockEnd(area), "<=", blockEnd(region.area), value)
        if (region.box?.clampBottom !== undefined) add(site, "line clamping", region.name, blockEnd(area), "<=", region.box.clampBottom, value)
      }
      // A local scroll/clip box stops horizontal overflow propagating to the
      // viewport. Its own outer box is still checked in its parent's region.
      if (rule === reflowRule && !control && !root && region.x !== "visible") return
    }
  }

  const boundedRegions = (regions: readonly Region[]): readonly Region[] => {
    if (rule !== reflowRule) return regions
    const edge = regions.findIndex((region) => region.viewport !== true && region.x !== "visible")
    // Local clipping still needs the source-to-scrollport checks for controls.
    // Use a neutral horizontal slot on the outer regions after that boundary.
    return edge === -1 ? regions : regions.map((region, index) => (index > edge && region.viewport === true ? { ...region, x: "visible", containsHorizontal: true } : region))
  }

  if (rule === reflowRule || rule === criticalRule) {
    for (const box of scene.boxes) {
      if (!styles.text(box.node).visibility) continue
      const critical = criticalField(box.node)
      const control = controlType(box.node)
      if (rule === criticalRule && (critical !== box.node || !control)) continue
      const regions = box.viewportFixed ? [{ ...viewport, x: "clip" as const, y: "clip" as const }] : boundedRegions(chain(box.parent))
      check(box.node, box.outer, regions, control)
    }
  }

  const addText = (part: LayoutText): void => {
    if (part.value.length === 0 || !styles.text(part.node).visibility) return
    const critical = criticalField(part.node)
    const control = nearestControl(part.node)
    if (rule === criticalRule && critical === undefined) return
    const node = rule === criticalRule ? critical! : rule === reflowRule && control !== undefined ? control : part.node
    check(node, part.rect, boundedRegions(chain(part.box)), control !== undefined, part.value)
    if (part.box.style.ellipsis && part.box.style.overflowX !== "visible") {
      if (rule === reflowRule && control === undefined) return
      const region = part.box.content
      const site = siteFor(node)
      if (part.box.style.direction === "ltr") add(site, "ellipsis", subjectName(part.box.node), inlineEnd(part.rect), "<=", inlineEnd(region), part.value)
      else add(site, "ellipsis", subjectName(part.box.node), part.rect.x, ">=", region.x, part.value)
    }
  }

  for (const part of scene.text) addText(part)
  return { goals }
}
