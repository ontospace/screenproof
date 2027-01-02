import type { Node } from "../../../lang/ts"
import { cssWide, valueOf } from "../../../extract/css/cascade"
import type { CssDocument, DocumentElement } from "../../../extract/css/document"
import { LayoutUnsupported } from "../../../extract/css/reflow/geometry"
import { cssText, type CssSource } from "../../../extract/css/syntax"
import type { MediaEnvironment } from "../../../extract/css/media"
import type { StyleValues } from "../../../extract/css/values"
import { styleSource, valuesFor } from "../../../extract/css/visual-order/styles"
import { Opaque } from "../storage/model"
import { LoopElement } from "./dom-values"
import type { LoopSchedule } from "./schedule"
import type { LoopTree } from "./tree"

const layoutSensitive = new Set([
  "position",
  "inset",
  "top",
  "bottom",
  "left",
  "right",
  "z-index",
  "transform",
  "clip",
  "clip-path",
  "content-visibility",
  "contain",
  "zoom",
  "transition",
  "animation",
  "overflow",
  "overflow-x",
  "overflow-y",
  "min-width",
  "max-width",
  "min-height",
  "max-height",
])

export class LoopStyles {
  readonly compiled
  readonly environments
  private environment?: MediaEnvironment
  private version = -1
  private cache?: { readonly elements: ReadonlyMap<LoopElement, DocumentElement>; readonly values: (node: DocumentElement) => StyleValues }
  private hovered?: LoopElement
  private pressed?: LoopElement

  constructor(
    readonly document: CssDocument,
    stylesheets: readonly CssSource[]
  ) {
    this.compiled = styleSource(document, stylesheets, 32, false)
    this.environments = this.compiled.media.environments
  }

  initialize(schedule: LoopSchedule, node: Node): void {
    if (this.environment !== undefined) return
    if (this.compiled.sheet.issues.length > 0 || this.compiled.media.exceeded || this.environments.length === 0)
      throw new Opaque(node, "Interaction style selection has unavailable styles or exceeded the media partition bound.")
    this.environment = schedule.choose(this.environments, "input", "CSS media environment")
  }

  setPointer(hovered: LoopElement | undefined, pressed: LoopElement | undefined): void {
    this.hovered = hovered
    this.pressed = pressed
    this.cache = undefined
  }

  requireHitProfile(node: Node): void {
    const unresolved = this.document.issues.find((issue) => issue.startsWith("stylesheet"))
    if (unresolved !== undefined) throw new Opaque(node, unresolved)
    if (this.compiled.sheet.keyframes.length > 0 || this.compiled.rules.some((rule) => rule.declarations.some((item) => layoutSensitive.has(item.property))))
      throw new Opaque(node, "Trusted pointer delivery needs spatial hit testing for the authored position, animation, or clipping rules.")
  }

  private snapshot(tree: LoopTree, anchor: Node): NonNullable<LoopStyles["cache"]> {
    if (this.cache !== undefined && this.version === tree.version) return this.cache
    this.initialize(tree.vm.loop, anchor)
    const environment = this.environment!
    const elements = tree.cssNodes(anchor)
    const document: CssDocument = {
      ...this.document,
      root: elements.get(tree.html)!,
      body: elements.get(tree.body)!,
      elements: [...elements.values()],
    }
    const focus = tree.focusTarget === undefined ? undefined : elements.get(tree.focusTarget)?.order
    const hover = this.hovered === undefined ? undefined : elements.get(this.hovered)?.order
    const press = this.pressed === undefined ? undefined : elements.get(this.pressed)?.order
    try {
      const values = valuesFor(document, this.compiled, environment, { focused: focus, hovered: hover, pressed: press, focusVisible: false })
      this.cache = { elements, values }
      this.version = tree.version
      return this.cache
    } catch (error) {
      if (!(error instanceof LayoutUnsupported)) throw error
      throw new Opaque(anchor, error.message)
    }
  }

  read(tree: LoopTree, element: LoopElement, property: "display" | "visibility" | "pointer-events", anchor: Node): string | undefined {
    const unresolved = this.document.issues.find((issue) => issue.startsWith("stylesheet"))
    if (unresolved !== undefined) throw new Opaque(anchor, unresolved)
    const { elements, values } = this.snapshot(tree, anchor)
    const subject = elements.get(element)
    if (subject === undefined) return undefined
    const inherited = property !== "display"
    for (let row: DocumentElement | undefined = subject; row !== undefined; row = row.parent) {
      const resolved = values(row).read(property, [], (tokens) => valueOf(cssWide(tokens) ?? cssText(tokens).trim().toLowerCase()))
      if (resolved.kind === "unknown") throw new Opaque(anchor, resolved.reason)
      if (resolved.kind === "value") {
        if (resolved.value === "revert" || resolved.value === "revert-layer") throw new Opaque(anchor, "Hit eligibility depends on a style origin or layer reset.")
        if (resolved.value === "initial") return undefined
        if (resolved.value === "inherit" || (inherited && resolved.value === "unset")) continue
        if (resolved.value !== "unset") return resolved.value
      }
      if (!inherited) break
    }
    return undefined
  }
}
