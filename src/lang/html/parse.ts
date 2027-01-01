// HTML front end. parse5 builds the browser tree; this module projects that tree to elements with exact source positions.
import { defaultTreeAdapter, html as spec, parseFragment, Parser, type DefaultTreeAdapterMap, type DefaultTreeAdapterTypes } from "parse5"

type Parse5Element = DefaultTreeAdapterTypes.Element
type Parse5Node = DefaultTreeAdapterTypes.Node

export type HtmlNamespace = "html" | "svg" | "math"

export interface HtmlAttribute {
  /** Value after character reference decoding. */
  readonly value: string
  readonly offset: number
}

export interface HtmlText {
  /** Number of element children before this text. */
  readonly beforeChild: number
  readonly value: string
  readonly offset: number
  readonly line: number
}

export interface HtmlPosition {
  readonly offset: number
  readonly line: number
}

export interface HtmlNode {
  readonly tag: string
  readonly namespace: HtmlNamespace
  readonly attributes: ReadonlyMap<string, HtmlAttribute>
  readonly parent?: HtmlNode
  readonly children: readonly HtmlNode[]
  readonly text: readonly HtmlText[]
  /** Position of the tag in the source. Absent for an element that the tree builder implied. */
  readonly source?: HtmlPosition
  /** Source range of the characters between the tags of a script or style element. */
  readonly raw?: HtmlRaw
  /** True inside the contents of a template element. */
  readonly inert: boolean
}

export interface HtmlRaw {
  readonly from: number
  readonly to: number
  readonly line: number
  /** False when the end tag is missing and the text continues to the end of the file. */
  readonly closed: boolean
}

export interface HtmlTree {
  /** True for a document that renders in no-quirks mode. */
  readonly standards: boolean
  /** Elements in tree order. Template contents follow their template element. */
  readonly elements: readonly HtmlNode[]
}

interface Adopted {
  readonly tag: HtmlPosition
  readonly attributes: Map<string, number>
}

const namespaceOf = (element: Parse5Element): HtmlNamespace => (element.namespaceURI === spec.NS.SVG ? "svg" : element.namespaceURI === spec.NS.MATHML ? "math" : "html")

const contentsOf = (node: Parse5Node): readonly Parse5Node[] => {
  if (defaultTreeAdapter.isElementNode(node) && node.tagName === "template" && "content" in node) return node.content.childNodes
  return "childNodes" in node ? node.childNodes : []
}

class PositionedParser extends Parser<DefaultTreeAdapterMap> {
  get location() {
    return this.currentToken?.location
  }
}

/** Parse a full document. A byte order mark becomes a space, so that offsets do not move. */
const parseDocument = (source: string): { readonly document: DefaultTreeAdapterTypes.Document; readonly adopted: ReadonlyMap<Parse5Element, Adopted> } => {
  const adopted = new Map<Parse5Element, Adopted>()
  const parser: PositionedParser = new PositionedParser({
    sourceCodeLocationInfo: true,
    treeAdapter: {
      ...defaultTreeAdapter,
      // A repeated <html> or <body> tag gives its new attributes to the existing element.
      adoptAttributes: (recipient, attributes) => {
        const location = parser.location
        if (location) {
          const entry = adopted.get(recipient) ?? { tag: { offset: location.startOffset, line: location.startLine }, attributes: new Map<string, number>() }
          const present = new Set(recipient.attrs.map(({ name }) => name))
          const offsets = "attrs" in location ? location.attrs : undefined
          for (const { name } of attributes) if (!present.has(name)) entry.attributes.set(name, offsets?.[name]?.startOffset ?? location.startOffset)
          if (entry.attributes.size > 0) adopted.set(recipient, entry)
        }
        defaultTreeAdapter.adoptAttributes(recipient, attributes)
      },
    },
  })
  parser.tokenizer.write(source.charCodeAt(0) === 0xfeff ? ` ${source.slice(1)}` : source, true)
  return { document: parser.document, adopted }
}

const attributesOf = (element: Parse5Element, fallback: number, adopted: Adopted | undefined): ReadonlyMap<string, HtmlAttribute> => {
  const offsets = element.sourceCodeLocation?.attrs
  return new Map(
    element.attrs.map(({ name, prefix, value }) => {
      const key = (prefix ? `${prefix}:${name}` : name).toLowerCase()
      return [key, { value, offset: offsets?.[key]?.startOffset ?? adopted?.attributes.get(name) ?? fallback }] as const
    })
  )
}

const rawOf = (element: Parse5Element, source: string): HtmlRaw | undefined => {
  const location = element.sourceCodeLocation
  if (!location?.startTag || namespaceOf(element) !== "html" || (element.tagName !== "script" && element.tagName !== "style")) return undefined
  return {
    from: location.startTag.endOffset,
    to: location.endTag?.startOffset ?? source.length,
    line: location.startTag.endLine,
    closed: location.endTag !== undefined,
  }
}

interface MutableNode extends HtmlNode {
  readonly children: HtmlNode[]
  readonly text: HtmlText[]
}

/** Read one HTML document as the tree that a browser with scripting enabled builds. */
export const readHtmlTree = (source: string): HtmlTree => {
  const { document, adopted } = parseDocument(source)
  const elements: HtmlNode[] = []
  const pending: { readonly node: Parse5Node; readonly parent?: MutableNode; readonly inert: boolean }[] = []
  const queue = (node: Parse5Node, parent: MutableNode | undefined, inert: boolean): void => {
    for (const child of [...contentsOf(node)].reverse()) pending.push({ node: child, inert, ...(parent ? { parent } : {}) })
  }
  queue(document, undefined, false)
  while (pending.length > 0) {
    const { node, parent, inert } = pending.pop()!
    if (defaultTreeAdapter.isTextNode(node)) {
      const location = node.sourceCodeLocation
      if (parent && location) parent.text.push({ beforeChild: parent.children.length, value: node.value, offset: location.startOffset, line: location.startLine })
      continue
    }
    if (!defaultTreeAdapter.isElementNode(node)) continue
    const location = node.sourceCodeLocation
    const extra = adopted.get(node)
    const position = location ? { offset: location.startOffset, line: location.startLine } : extra?.tag
    const raw = rawOf(node, source)
    const entry: MutableNode = {
      tag: node.tagName.toLowerCase(),
      namespace: namespaceOf(node),
      attributes: attributesOf(node, position?.offset ?? 0, extra),
      children: [],
      text: [],
      inert,
      ...(parent ? { parent } : {}),
      ...(position ? { source: position } : {}),
      ...(raw ? { raw } : {}),
    }
    parent?.children.push(entry)
    elements.push(entry)
    queue(node, entry, inert || (entry.namespace === "html" && entry.tag === "template"))
  }
  return { standards: document.mode === spec.DOCUMENT_MODE.NO_QUIRKS, elements }
}

/** Source text of every script element in tree order, template contents included. */
export const htmlScriptBodies = (source: string): readonly { readonly start: number; readonly text: string }[] =>
  readHtmlTree(source).elements.flatMap(({ tag, raw }) => (tag === "script" && raw ? [{ start: raw.from, text: source.slice(raw.from, raw.to) }] : []))

/** Decode the character references of raw HTML text with the complete entity table. Line ends become "\n" and null characters go away, as in the browser tree. */
export const decodeHtmlText = (raw: string): string =>
  parseFragment(raw.replaceAll("<", "&lt;"))
    .childNodes.map((node) => (defaultTreeAdapter.isTextNode(node) ? node.value : ""))
    .join("")
