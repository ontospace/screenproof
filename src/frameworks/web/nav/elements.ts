import type { Node } from "../../../lang/ts"
import type { Site } from "./model"
import { EventTargetValue } from "./events"
import type { BrowserPromise, Value } from "./values"

export class ElementValue extends EventTargetValue {
  readonly attrs = new Map<string, Value>()
  readonly attrSites = new Map<string, Site>()
  readonly children: ElementValue[] = []
  parent: ElementValue | undefined
  image: BrowserPromise | undefined
  imageSource: string | undefined
  imageGeneration = 0
  submitDispatch = false
  clicking = false
  originNode: Node | undefined
  constructor(
    readonly tag: string,
    readonly id: number,
    readonly site: Site
  ) {
    super(tag === "#document" ? "Document" : "Element")
  }

  get connected(): boolean {
    if (this.tag === "#document") return true
    for (let element = this.parent; element !== undefined; element = element.parent) {
      if (element.tag === "#document") return true
    }
    return false
  }

  get ancestors(): ElementValue[] {
    const nodes: ElementValue[] = []
    for (let owner = this.parent; owner !== undefined; owner = owner.parent) nodes.push(owner)
    return nodes
  }

  get descendants(): ElementValue[] {
    return this.children.flatMap((element) => [element, ...element.descendants])
  }

  detach(): void {
    if (this.parent === undefined) return
    const index = this.parent.children.indexOf(this)
    if (index >= 0) this.parent.children.splice(index, 1)
    this.parent = undefined
  }

  append(child: ElementValue): boolean {
    if (child === this || this.ancestors.includes(child)) return false
    child.detach()
    child.parent = this
    this.children.push(child)
    return true
  }
}

export const isForm = (value: Value): value is ElementValue => value instanceof ElementValue && value.tag === "form"
