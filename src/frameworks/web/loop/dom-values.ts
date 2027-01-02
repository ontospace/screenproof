import type { Node } from "../../../lang/ts"
import { RecordValue, scalar, undef, type Value } from "../storage/values"
import type { Site } from "./model"

export interface LoopListener {
  readonly event: string
  readonly callback: Value
  readonly site: Site
  readonly node: Node
  readonly registrar: number
  readonly capture: boolean
  readonly passive: boolean
  readonly once: boolean
  readonly protected: boolean
  removed: boolean
  property?: boolean
}

export class LoopTarget extends RecordValue {
  readonly listeners: LoopListener[] = []

  constructor(
    type: string,
    readonly id: number
  ) {
    super(type, id)
  }
}

export class LoopElement extends LoopTarget {
  readonly attrs = new Map<string, string>()
  readonly children: LoopElement[] = []
  readonly style = new LoopStyle(this)
  readonly dataset = new LoopDataset(this)
  parent?: LoopElement | LoopTarget
  text = ""

  constructor(
    id: number,
    readonly tag: string
  ) {
    super("element", id)
  }

  get linked(): boolean {
    for (let current = this.parent; current !== undefined; current = current instanceof LoopElement ? current.parent : undefined) if (current.type === "document") return true
    return false
  }

  get depth(): number {
    let depth = 0
    for (let current = this.parent; current instanceof LoopElement; current = current.parent) depth += 1
    return depth + 1
  }
}

export class LoopStyle extends RecordValue {
  readonly declarations = new Map<string, string>()
  constructor(readonly element: LoopElement) {
    super("CSSStyleDeclaration")
  }

  setInline(value: string): void {
    this.declarations.clear()
    for (const declaration of value.split(";")) {
      const colon = declaration.indexOf(":")
      if (colon < 0) continue
      const property = declaration.slice(0, colon).trim().toLowerCase()
      const propertyValue = declaration.slice(colon + 1).trim()
      if (property !== "" && propertyValue !== "") this.declarations.set(property, propertyValue)
    }
  }

  get inline(): string {
    return [...this.declarations].map(([name, value]) => `${name}: ${value};`).join(" ")
  }
}

export class LoopEvent extends RecordValue {
  target?: LoopTarget
  current?: LoopTarget
  phase = 0
  prevented = false
  stopped = false
  immediatelyStopped = false
  passive = false
  dispatching = false

  constructor(
    readonly event: string,
    readonly bubbles: boolean,
    readonly cancelable: boolean,
    readonly trusted = false,
    readonly data: Value = undef
  ) {
    super("event")
  }

  read(key: string): Value | undefined {
    switch (key) {
      case "type":
        return scalar(this.event)
      case "bubbles":
        return scalar(this.bubbles)
      case "cancelable":
        return scalar(this.cancelable)
      case "isTrusted":
        return scalar(this.trusted)
      case "defaultPrevented":
        return scalar(this.prevented)
      case "target":
        return this.target ?? scalar(null)
      case "currentTarget":
        return this.current ?? scalar(null)
      case "eventPhase":
        return scalar(this.phase)
      case "data":
      case "detail":
        return this.data
      default:
        return this.properties.get(key)
    }
  }
}

export const field = (value: Value, name: string): Value | undefined => (value instanceof RecordValue ? value.properties.get(name) : undefined)
export const hasTag = (target: LoopTarget, tags: readonly string[]): target is LoopElement => target instanceof LoopElement && tags.includes(target.tag)

export class LoopDataset extends RecordValue {
  constructor(readonly element: LoopElement) {
    super("DOMStringMap")
  }

  attribute(key: string): string {
    return "data-" + [...key].map((ch) => (ch >= "A" && ch <= "Z" ? "-" + ch.toLowerCase() : ch)).join("")
  }
}
