import { readHtmlTree, type HtmlNamespace } from "../../lang/html/parse"

export interface Attribute {
  readonly value: string
  readonly offset: number
}

export interface HtmlElement {
  readonly tag: string
  readonly offset: number
  readonly attributes: ReadonlyMap<string, Attribute>
  readonly inHead: boolean
  readonly namespace: HtmlNamespace
  readonly raw?: { readonly from: number; readonly to: number }
}

export interface HtmlModel {
  readonly elements: readonly HtmlElement[]
  readonly gap?: { readonly offset: number; readonly reason: string }
}

/** Project the browser tree to its active elements. Template contents are inert, and an implied
 * element has no attributes and no source position, so neither is in the result. */
export const lowerHtml = (source: string): HtmlModel => {
  const elements: HtmlElement[] = []
  // The tree builder can clone a formatting element. Every clone has the position of the same tag.
  const seen = new Set<number>()
  let gap: HtmlModel["gap"]
  for (const node of readHtmlTree(source).elements) {
    if (node.inert || node.source === undefined || seen.has(node.source.offset)) continue
    const { offset } = node.source
    seen.add(offset)
    if (node.tag === "script" && node.namespace !== "html") gap ??= { offset, reason: "SVG or MathML script handling is outside the HTML script data model." }
    elements.push({
      tag: node.tag,
      offset,
      attributes: node.attributes,
      inHead: node.namespace === "html" && node.parent?.tag === "head",
      namespace: node.namespace,
      ...(node.raw ? { raw: node.raw } : {}),
    })
  }
  return { elements, ...(gap ? { gap } : {}) }
}
