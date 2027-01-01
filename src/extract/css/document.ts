import { readHtmlTree, type HtmlNode } from "../../lang/html/parse"
import { resolveCssPath } from "./paths"
import { parseStylesheets, type CssSite, type CssSource, type Declaration } from "./syntax"

export interface DocumentElement extends CssSite {
  readonly tag: string
  readonly attributes: ReadonlyMap<string, string>
  readonly parent?: DocumentElement
  readonly previous?: DocumentElement
  readonly children: DocumentElement[]
  readonly order: number
  /** Start of the tag in the source. Absent for an implied element. */
  readonly offset?: number
  /** True when the tree builder implied this element. Its line is then the line of its nearest written ancestor. */
  readonly implied?: true
  /** Source text between the tags of a script or style element, with its UTF-16 offset. */
  readonly raw?: { readonly start: number; readonly text: string }
}

export interface CssDocument {
  readonly file: string
  readonly root: DocumentElement
  readonly body: DocumentElement
  readonly elements: readonly DocumentElement[]
  readonly sheets: readonly CssSource[]
  readonly issues: readonly string[]
  readonly text?: ReadonlyMap<DocumentElement, readonly DocumentText[]>
  readonly textIsDecoded?: boolean
}

export interface DocumentText {
  readonly beforeChild: number
  readonly line: number
  readonly value: string
}

export interface CssDocumentOptions {
  readonly collectText?: boolean
  readonly allowInlineStyle?: boolean
}

const opaqueTreeTags = new Set(["svg", "math", "template", "iframe", "object", "dialog", "noscript", "slot", "select"])
/** Elements whose text is not rendered as document text. */
const hiddenTextTags = new Set(["html", "head", "script", "style", "title", "noscript", "iframe", "noembed", "noframes"])
/** Elements whose markup stays text while scripting is enabled. */
const unparsedTags = new Set(["noscript", "iframe", "noembed", "noframes"])

const spaces = /[\t\n\f\r ]/

const isAncestor = (ancestor: DocumentElement, node: DocumentElement): boolean => {
  for (let cursor = node.parent; cursor !== undefined; cursor = cursor.parent) if (cursor === ancestor) return true
  return false
}

const depthOf = (node: HtmlNode): number => {
  let depth = 0
  for (let cursor: HtmlNode | undefined = node; cursor !== undefined; cursor = cursor.parent) depth += 1
  return depth
}

/** Project the browser tree of one standards-mode document. A document in quirks mode, a frameset document
 * and a document over the size limits have no projection. */
export const readCssDocument = (html: CssSource, files: ReadonlyMap<string, CssSource>, options: CssDocumentOptions = {}): CssDocument | undefined => {
  const tree = readHtmlTree(html.source)
  if (!tree.standards || tree.elements.length > 4096) return undefined
  const elements: DocumentElement[] = []
  const projected = new Map<HtmlNode, DocumentElement>()
  const issues = new Set<string>()
  const sheets: CssSource[] = []
  const chunks = new Map<DocumentElement, readonly DocumentText[]>()
  for (const source of tree.elements) {
    const { tag, raw } = source
    // A browser does not run an unclosed script, and markup inside unparsed text is not a script entry.
    if (depthOf(source) > 80 || raw?.closed === false) return undefined
    // The text of an SVG or MathML script is parsed markup, which has no exact source slice.
    if (tag === "script" && raw === undefined) return undefined
    if (unparsedTags.has(tag) && source.text.some(({ value }) => value.toLowerCase().includes("<script"))) return undefined
    const parent = source.parent && projected.get(source.parent)
    const previous = parent?.children.at(-1)
    const attributes = new Map([...source.attributes].map(([name, { value }]) => [name, value] as const))
    const node: DocumentElement = {
      file: html.filePath,
      line: source.source?.line ?? parent?.line ?? 1,
      tag,
      attributes,
      children: [],
      order: elements.length,
      ...(source.source ? { offset: source.source.offset } : { implied: true as const }),
      ...(parent ? { parent } : {}),
      ...(previous ? { previous } : {}),
      ...(raw ? { raw: { start: raw.from, text: html.source.slice(raw.from, raw.to) } } : {}),
    }
    projected.set(source, node)
    elements.push(node)
    parent?.children.push(node)
    if (opaqueTreeTags.has(tag) || tag.includes("-") || tag.includes(":")) issues.add(`element <${tag}> needs generated, foreign, or interactive DOM semantics`)
    if ((!options.allowInlineStyle && attributes.has("style")) || [...attributes.keys()].some((key) => key.startsWith("on")))
      issues.add("inline styling or event handlers are outside the static document model")
    if (tag === "base" || tag === "script") issues.add(`<${tag}> can change stylesheet or document state`)
    if (options.collectText && !hiddenTextTags.has(tag) && source.text.length > 0)
      chunks.set(
        node,
        source.text.map(({ beforeChild, line, value }) => ({ beforeChild, line, value }))
      )
    const media = attributes.get("media")
    const condition = media ? { media } : {}
    const relations = attributes.get("rel")?.toLowerCase().split(spaces) ?? []
    if (tag === "link" && source.namespace === "html" && relations.includes("stylesheet")) {
      if (relations.includes("alternate") || attributes.has("disabled")) {
        issues.add("an alternate or disabled stylesheet needs an active stylesheet selection")
      } else {
        const reference = attributes.get("href")
        const path = reference === undefined ? undefined : resolveCssPath(html.filePath, reference)
        const file = path === undefined ? undefined : files.get(path)
        if (file === undefined) issues.add(`stylesheet '${reference ?? ""}' is missing from the local snapshot`)
        else sheets.push({ ...file, ...condition })
      }
    }
    if (tag === "style") {
      const type = attributes.get("type")
      if (type !== undefined && type !== "" && type.toLowerCase() !== "text/css") continue
      const line = raw?.line ?? source.text[0]?.line ?? node.line
      sheets.push({ filePath: html.filePath, source: "\n".repeat(line - 1) + source.text.map(({ value }) => value).join(""), ...condition })
    }
  }
  const root = elements[0]
  const body = root?.children.find(({ tag }) => tag === "body")
  if (root === undefined || body === undefined) return undefined
  return { file: html.filePath, root, body, elements, sheets, issues: [...issues], ...(options.collectText ? { text: chunks, textIsDecoded: true } : {}) }
}

const formControls = new Set(["button", "input", "select", "textarea"])

export const canKeyboardFocus = (node: DocumentElement): boolean => {
  if (node.attributes.has("disabled") || (node.tag === "input" && node.attributes.get("type")?.toLowerCase() === "hidden")) return false
  for (let current: DocumentElement | undefined = node; current !== undefined; current = current.parent) {
    if (current.attributes.has("hidden") || current.attributes.has("inert") || (current.tag === "fieldset" && current.attributes.has("disabled"))) return false
  }
  const tab = node.attributes.get("tabindex")
  if (tab !== undefined) return /^\+?\d+$/.test(tab.trim()) && Number(tab) <= 32767
  return formControls.has(node.tag) || (node.tag === "a" && node.attributes.has("href")) || node.attributes.get("contenteditable") === "true"
}

export const documentElementId = (node: DocumentElement): string => {
  const id = node.attributes.get("id")
  if (node.implied) return `implied ${node.tag} in ${node.file}`
  return id === undefined ? `${node.tag} at ${node.file}:${node.line}` : `#${id}`
}

export const within = (node: DocumentElement, descendant: DocumentElement): boolean => node === descendant || isAncestor(node, descendant)

/** Parse the CSS declaration list of one static HTML style attribute. */
export const readInlineDeclarations = (node: DocumentElement): readonly Declaration[] | undefined => {
  const raw = node.attributes.get("style")
  if (raw === undefined) return []
  const source = `* { ${raw} }`
  const parsed = parseStylesheets([{ filePath: node.file, source }])
  if (parsed.issues.length !== 0 || parsed.rules.length !== 1 || parsed.keyframes.length !== 0) return undefined
  return parsed.rules[0]!.declarations.map((declaration) => ({ ...declaration, line: declaration.line + node.line - 1 }))
}
