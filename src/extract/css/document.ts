import { resolveCssPath } from "./paths"
import { parseStylesheets, type CssSite, type CssSource, type Declaration } from "./syntax"

export interface DocumentElement extends CssSite {
  readonly tag: string
  readonly attributes: ReadonlyMap<string, string>
  readonly parent?: DocumentElement
  readonly previous?: DocumentElement
  readonly children: DocumentElement[]
  readonly order: number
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

const voidTags = new Set(["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"])
const implicitTreeTags = new Set(["html", "head", "body", "table", "tbody", "thead", "tfoot", "tr", "td", "th", "colgroup", "option", "optgroup", "p", "li", "dt", "dd"])
const opaqueTreeTags = new Set(["svg", "math", "template", "iframe", "object", "dialog", "noscript", "slot", "select"])
const rawTextTags = new Set(["style", "script", "textarea", "title", "xmp", "plaintext"])

const spaces = /[\t\n\f\r ]/
const empty = (text: string): boolean => !/[^\t\n\f\r ]/.test(text)

const readAttributes = (input: string): { readonly attributes: ReadonlyMap<string, string>; readonly valid: boolean } => {
  const attributes = new Map<string, string>()
  let i = 0
  while (i < input.length) {
    while (i < input.length && spaces.test(input[i]!)) i += 1
    if (i === input.length) break
    const name = /^[^\t\n\f\r "'<>/=]+/.exec(input.slice(i))?.[0]?.toLowerCase()
    if (name === undefined) return { attributes, valid: false }
    i += name.length
    while (i < input.length && spaces.test(input[i]!)) i += 1
    let value = ""
    if (input[i] === "=") {
      i += 1
      while (i < input.length && spaces.test(input[i]!)) i += 1
      const quote = input[i] === '"' || input[i] === "'" ? input[i]! : undefined
      if (quote !== undefined) {
        const end = input.indexOf(quote, i + 1)
        if (end < 0) return { attributes, valid: false }
        value = input.slice(i + 1, end)
        i = end + 1
      } else {
        value = /^[^\t\n\f\r "'`<>=]+/.exec(input.slice(i))?.[0] ?? ""
        if (value === "") return { attributes, valid: false }
        i += value.length
      }
    }
    if (value.includes("&")) return { attributes, valid: false }
    if (!attributes.has(name)) attributes.set(name, value)
  }
  return { attributes, valid: true }
}

const isAncestor = (ancestor: DocumentElement, node: DocumentElement): boolean => {
  for (let cursor = node.parent; cursor !== undefined; cursor = cursor.parent) if (cursor === ancestor) return true
  return false
}

export const readCssDocument = (html: CssSource, files: ReadonlyMap<string, CssSource>, options: CssDocumentOptions = {}): CssDocument | undefined => {
  const text = html.source
  const doctype = /^\s*<!doctype[\t\n\f\r ]+html[\t\n\f\r ]*>/i.exec(text)
  if (doctype === null) return undefined
  const stack: DocumentElement[] = []
  const elements: DocumentElement[] = []
  const issues = new Set<string>()
  const sheets: CssSource[] = []
  const chunks = new Map<DocumentElement, DocumentText[]>()
  let line = 1
  let i = 0
  const consume = (end: number): void => {
    line += (text.slice(i, end).match(/\r\n|[\n\r]/g) ?? []).length
    i = end
  }
  const addText = (end: number): boolean => {
    if (!options.collectText || end === i) return true
    const parent = stack.at(-1)
    const value = text.slice(i, end)
    if (parent === undefined || parent.tag === "html" || parent.tag === "head") return empty(value)
    const existing = chunks.get(parent) ?? []
    existing.push({ beforeChild: parent.children.length, line, value })
    chunks.set(parent, existing)
    return true
  }
  consume(doctype[0].length)
  while (i < text.length) {
    const tagStart = text.indexOf("<", i)
    if (tagStart < 0) {
      if (!addText(text.length)) return undefined
      break
    }
    if (stack.length === 0 && !empty(text.slice(i, tagStart))) return undefined
    if (!addText(tagStart)) return undefined
    consume(tagStart)
    if (text.startsWith("<!--", i)) {
      const end = text.indexOf("-->", i + 4)
      if (end < 0) return undefined
      consume(end + 3)
      continue
    }
    const start = /^<(\/?)([A-Za-z][\w:-]*)/.exec(text.slice(i))
    if (start === null) return undefined
    const tag = start[2]!.toLowerCase()
    let end = i + start[0].length
    let quote: string | undefined
    for (; end < text.length; end += 1) {
      const char = text[end]!
      if (quote !== undefined) {
        if (char === quote) quote = undefined
      } else if (char === '"' || char === "'") quote = char
      else if (char === ">") break
    }
    if (end === text.length) return undefined
    const attributes = readAttributes(text.slice(i + start[0].length, end))
    const site = { file: html.filePath, line }
    consume(end + 1)
    if (start[1] === "/") {
      if (stack.at(-1)?.tag !== tag || attributes.attributes.size > 0 || !attributes.valid) return undefined
      stack.pop()
      continue
    }
    const parent = stack.at(-1)
    const node: DocumentElement = {
      ...site,
      tag,
      attributes: attributes.attributes,
      children: [],
      order: elements.length,
      ...(parent === undefined ? {} : { parent, ...(parent.children.length === 0 ? {} : { previous: parent.children.at(-1)! }) }),
    }
    if (opaqueTreeTags.has(tag) || tag.includes("-") || tag.includes(":")) issues.add(`element <${tag}> needs generated, foreign, or interactive DOM semantics`)
    if (!attributes.valid || (implicitTreeTags.has(tag) && stack.some((item) => tag !== "html" && tag !== "head" && tag !== "body" && item.tag === tag))) return undefined
    if ((!options.allowInlineStyle && node.attributes.has("style")) || [...node.attributes.keys()].some((key) => key.startsWith("on")))
      issues.add("inline styling or event handlers are outside the static document model")
    if (tag === "base" || tag === "script") issues.add(`<${tag}> can change stylesheet or document state`)
    elements.push(node)
    parent?.children.push(node)
    if (tag === "link" && node.attributes.get("rel")?.toLowerCase().split(spaces).includes("stylesheet")) {
      if (node.attributes.get("rel")?.includes("alternate") || node.attributes.has("disabled")) {
        issues.add("an alternate or disabled stylesheet needs an active stylesheet selection")
      } else {
        const reference = node.attributes.get("href")
        const path = reference === undefined ? undefined : resolveCssPath(html.filePath, reference)
        const file = path === undefined ? undefined : files.get(path)
        const media = node.attributes.get("media")
        if (file === undefined) issues.add(`stylesheet '${reference ?? ""}' is missing from the local snapshot`)
        else sheets.push({ ...file, ...(media === undefined || media.length === 0 ? {} : { media }) })
      }
    }
    if (voidTags.has(tag)) continue
    if (rawTextTags.has(tag)) {
      const close = new RegExp(`</${tag}[\\t\\n\\f\\r ]*>`, "ig")
      close.lastIndex = i
      const result = close.exec(text)
      if (result === null) return undefined
      if (tag === "style") {
        const media = node.attributes.get("media")
        const type = node.attributes.get("type")
        if (type === undefined || type.toLowerCase() === "text/css")
          sheets.push({
            filePath: html.filePath,
            source: "\n".repeat(line - 1) + text.slice(i, result.index),
            ...(media === undefined || media.length === 0 ? {} : { media }),
          })
      }
      if (options.collectText && tag === "textarea") chunks.set(node, [{ beforeChild: 0, line, value: text.slice(i, result.index) }])
      consume(result.index + result[0].length)
      continue
    }
    stack.push(node)
    if (stack.length > 80 || elements.length > 4096) return undefined
  }
  const roots = elements.filter(({ parent }) => parent === undefined)
  const root = roots.length === 1 && roots[0]?.tag === "html" ? roots[0] : undefined
  const body = root?.children.find(({ tag }) => tag === "body")
  if (stack.length > 0 || root === undefined || body === undefined || root.children.filter(({ tag }) => tag === "body").length !== 1) return undefined
  if (!root.children.every(({ tag }) => tag === "head" || tag === "body")) return undefined
  if (
    elements.some(
      (node) =>
        node.tag !== "head" && node.tag !== "html" && node.tag !== "body" && node.parent?.tag === "head" && !["meta", "base", "link", "title", "style", "script"].includes(node.tag)
    )
  )
    return undefined
  return { file: html.filePath, root, body, elements, sheets, issues: [...issues], ...(options.collectText ? { text: chunks } : {}) }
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
