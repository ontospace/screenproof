import type { Node } from "../../../lang/ts"
import type { DocumentElement } from "../../../extract/css/document"
import type { MediaEnvironment } from "../../../extract/css/media"
import type { CssSource, CssSite } from "../../../extract/css/syntax"

export const FIXED = "web/css-animated-fixed-trap"
export const FOCUS = "web/dom-toplayer-focus-trap"
export const SHADOW = "web/shadow-dom-retargeting"
export const WAIT = "web/transitionend-reduced-motion-deadlock"
export const LIVE = "web/live-collection-mutation-loop"

export type DomRule = typeof FIXED | typeof FOCUS | typeof SHADOW | typeof WAIT | typeof LIVE

export interface DomSite extends CssSite {
  readonly column?: number
}

export interface Projection extends DomSite {
  readonly rule: DomRule
  readonly proposition: string
  readonly property: string
  readonly violation: string
  readonly witness: Readonly<Record<string, unknown>>
  readonly level?: "bounded-model-checked"
}

export interface Incomplete extends DomSite {
  readonly rule: DomRule
  readonly reason: string
}

export const dfy = (value: boolean | number | bigint): string => {
  if (typeof value === "boolean") return String(value)
  if (typeof value === "number" && !Number.isSafeInteger(value)) throw new Error("Expected an exact integer.")
  return value < 0 ? `(${value})` : String(value)
}
export const seq = (xs: readonly (string | number)[]): string => `[${xs.join(", ")}]`
export const relation = (name: string, ...xs: readonly (string | boolean | number | bigint)[]): string =>
  `${name}(${xs.map((item) => (typeof item === "string" ? item : dfy(item))).join(", ")})`

export type DomTag = "document" | "element" | "shadow"
export class DomNode {
  parent: DomNode | undefined
  shadow: DomNode | undefined
  readonly children: DomNode[] = []
  readonly attrs = new Map<string, string>()
  readonly properties = new Map<string, unknown>()
  constructor(
    readonly id: number,
    readonly tag: string,
    readonly kind: DomTag,
    readonly site: DomSite,
    readonly shadowMode?: "open" | "closed",
    readonly host?: DomNode
  ) {}
}

export interface DomSnapshot {
  readonly root: DocumentElement
  readonly tree: ReadonlyMap<DomNode, DocumentElement>
  readonly nodes: ReadonlyMap<DocumentElement, DomNode>
  readonly connected: readonly DomNode[]
  readonly top: readonly DomNode[]
  readonly modal: DomNode | undefined
  readonly focused: DomNode | undefined
  readonly environment: MediaEnvironment
  readonly hover?: DomNode
}

export interface InputDocument {
  readonly path: string
  readonly html?: import("../../../extract/css/document").CssDocument
  readonly scripts: readonly string[]
  readonly styleSources: readonly CssSource[]
  readonly styleOrderKnown: boolean
  readonly assumptions: readonly string[]
  readonly issues: readonly string[]
}

export interface SiteFactory {
  site(node: Node): DomSite
}

export class Unsupported extends Error {
  constructor(
    readonly site: CssSite,
    message: string
  ) {
    super(message)
  }
}

export const label = (node: DomNode): string => (node.attrs.has("id") ? `#${node.attrs.get("id")}` : `${node.tag}@${node.id}`)

export const inclusiveParents = (node: DomNode): DomNode[] => {
  const result: DomNode[] = []
  for (let current: DomNode | undefined = node; current !== undefined; current = current.parent) result.push(current)
  return result
}

export const eventParents = (node: DomNode, composed: boolean): DomNode[] => {
  const result: DomNode[] = []
  for (let current: DomNode | undefined = node; current !== undefined; current = current.kind === "shadow" && composed ? current.host : current.parent) result.push(current)
  return result
}
