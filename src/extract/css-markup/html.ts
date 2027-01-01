// Lower one HTML page to markup elements and its stylesheets.
import { cssText } from "../../lang/css/tokens"
import { readCssDocument, readInlineDeclarations, type DocumentElement } from "../css/document"
import type { CssSource } from "../css/syntax"
import type { Lowered } from "./jsx"
import { noClasses, words, type Draft, type MarkupPage } from "./model"

const metadata = new Set(["head", "meta", "link", "style", "script", "title", "base", "template"])

export const lowerHtml = (source: CssSource, files: ReadonlyMap<string, CssSource>): Lowered & { readonly page?: MarkupPage } => {
  const document = readCssDocument(source, files, { allowInlineStyle: true, collectText: true })
  const file = source.filePath
  if (document === undefined)
    return { elements: [], slots: [], open: [{ file, line: 1, reason: "the page is outside the supported HTML documents (standards mode, at most 4096 elements)" }] }
  const made = new Map<DocumentElement, Draft>()
  const open: { file: string; line: number; reason: string }[] = []
  for (const node of document.elements) {
    if (metadata.has(node.tag)) continue
    const parent = node.parent === undefined ? undefined : made.get(node.parent)
    const style = readInlineDeclarations(node)
    const text = node.attributes.get("class")
    if (node.tag.includes("-")) open.push({ file, line: node.line, reason: `the custom element <${node.tag}> can create markup` })
    const element: Draft = {
      file,
      line: node.line,
      tag: node.tag,
      kind: "host",
      owner: file,
      classes: text === undefined ? noClasses : { parts: [{ when: { kind: "true" }, names: words(text) }] },
      attributes: node.attributes,
      spread: false,
      events: new Set([...node.attributes.keys()].filter((name) => name.startsWith("on")).map((name) => name.slice(2))),
      ...(style === undefined ? {} : { inline: new Map(style.map(({ property, value }) => [property, cssText(value)])) }),
      ...(parent === undefined ? {} : { parent }),
      children: [],
      text: document.text?.get(node)?.some(({ value }) => value.trim() !== "") === true ? "always" : "none",
    }
    parent?.children.push(element)
    made.set(node, element)
  }
  const missing = document.issues.filter((issue) => issue.includes("stylesheet"))
  return { elements: [...made.values()], slots: [], open, page: { sheets: document.sheets, issues: missing } }
}
