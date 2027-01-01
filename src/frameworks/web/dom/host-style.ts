import { readCssDocument, type DocumentElement } from "../../../extract/css/document"
import { cssText, parseStylesheets, type CssSite } from "../../../extract/css/syntax"
import { type DomNode, type DomSnapshot, Unsupported } from "./model"
import { valueOf, invalid } from "../../../extract/css/cascade"
import { type DomStyles, displayOf } from "./styles"
import { transitions } from "./motion"
import { position } from "./layout"
import type { DomTree } from "./tree"

const declarations = (target: DomNode) => {
  const raw = target.attrs.get("style") ?? ""
  return parseStylesheets([{ filePath: target.site.file, source: `* { ${raw} }` }]).rules[0]?.declarations ?? []
}

export const serializedInlineProperty = (target: DomNode, property: string): string => cssText(declarations(target).findLast((item) => item.property === property)?.value ?? [])

export const setInlineProperty = (tree: DomTree, target: DomNode, property: string, value: string, important = false): void => {
  const rows = declarations(target)
    .filter((decl) => decl.property !== property)
    .map((decl) => `${decl.property}: ${cssText(decl.value)}${decl.important ? " !important" : ""};`)
  if (value !== "") rows.push(`${property}: ${value}${important ? " !important" : ""};`)
  tree.attr(target, "style", rows.join(" "))
}

const seconds = (milliseconds: number): string => `${milliseconds / 1000}s`

export const computedStyle = (styles: DomStyles, state: DomSnapshot, node: DomNode, property: string): string => {
  if (property === "display") return displayOf(styles, state, node)
  if (property === "position") return position(styles, state, node)
  if (property === "opacity")
    return styles.slot(state, node, property, "1", (tokens) => {
      const raw = cssText(tokens)
      const amount = raw.endsWith("%") ? Number(raw.slice(0, -1)) / 100 : Number(raw)
      return Number.isFinite(amount) ? valueOf(String(Math.min(1, Math.max(0, amount)))) : invalid
    })
  if (property.startsWith("transition-")) {
    const rows = transitions(styles, state, node)
    if (property === "transition-duration") return rows.length === 0 ? "0s" : rows.map((item) => seconds(item.duration)).join(", ")
    if (property === "transition-delay") return rows.length === 0 ? "0s" : rows.map((item) => seconds(item.delay)).join(", ")
    if (property === "transition-property") return rows.length === 0 ? "none" : rows.map((item) => item.property).join(", ")
  }
  if (property.startsWith("animation-")) {
    const rows = styles.animations(state, node)
    if (property === "animation-duration") return rows.length === 0 ? "0s" : rows.map((item) => seconds(item.duration)).join(", ")
    if (property === "animation-delay") return rows.length === 0 ? "0s" : rows.map((item) => seconds(item.delay)).join(", ")
    if (property === "animation-name") return rows.length === 0 ? "none" : rows.map((item) => item.name ?? "none").join(", ")
    if (property === "animation-iteration-count") return rows.length === 0 ? "1" : rows.map((item) => item.iteration).join(", ")
  }
  throw new Unsupported(node.site, `Computed CSS serialization for '${property}' is outside the DOM model.`)
}

export const replaceMarkup = (tree: DomTree, target: DomNode, source: string, site: CssSite): void => {
  if (["table", "tbody", "thead", "tfoot", "tr", "colgroup", "select", "textarea", "style", "script"].includes(target.tag))
    throw new Unsupported(site, `Fragment parsing under <${target.tag}> requires a context-specific tree builder.`)
  const parsed = readCssDocument({ filePath: site.file, source: `<!doctype html><html><body>${source}</body></html>` }, new Map())
  if (parsed === undefined || parsed.issues.some((item) => !item.includes("inline styling")))
    throw new Unsupported(site, "The DOM fragment uses unmodeled HTML parsing or embedded behavior.")
  for (const child of [...target.children]) tree.detach(child)
  const attach = (element: DocumentElement, parent: DomNode): void => {
    if (["script", "style", "link", "template", "slot"].includes(element.tag)) throw new Unsupported(site, "The HTML fragment can change script, style, or shadow routing.")
    const node = tree.make(element.tag, site)
    for (const [name, value] of element.attributes) {
      if (name.startsWith("on")) throw new Unsupported(site, "The HTML fragment contains an inline event handler.")
      tree.attr(node, name, value)
    }
    tree.insert(parent, node)
    for (const child of element.children) attach(child, node)
  }
  for (const element of parsed.body.children) attach(element, target)
}
