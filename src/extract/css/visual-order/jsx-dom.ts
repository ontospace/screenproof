import type { Node } from "typescript"
import { lineOf } from "../../../verify/ast-utils"
import { evaluate } from "../../../verify/hydration/terms"
import type { Element, State, Value } from "../../../verify/jsx-audit/model"
import type { CssDocument, DocumentElement, DocumentText } from "../document"
import { resolveCssPath } from "../paths"
import { isSymbol, tokenizeCss, topLevelIndex, type CssSite, type CssSource } from "../syntax"
import { JsxLayoutGap, type RenderAssignment, type Rendered } from "./jsx-render"

const unitless = new Set([
  "animationIterationCount",
  "aspectRatio",
  "borderImageOutset",
  "borderImageSlice",
  "borderImageWidth",
  "columnCount",
  "columns",
  "fillOpacity",
  "flex",
  "flexGrow",
  "flexShrink",
  "fontWeight",
  "gridArea",
  "gridColumn",
  "gridColumnEnd",
  "gridColumnStart",
  "gridRow",
  "gridRowEnd",
  "gridRowStart",
  "lineClamp",
  "lineHeight",
  "opacity",
  "order",
  "orphans",
  "readingOrder",
  "scale",
  "strokeDasharray",
  "strokeDashoffset",
  "strokeMiterlimit",
  "strokeOpacity",
  "strokeWidth",
  "widows",
  "zIndex",
  "zoom",
])
const boolAttributes = new Set([
  "allowFullScreen",
  "async",
  "autoFocus",
  "autoPlay",
  "checked",
  "controls",
  "default",
  "defer",
  "disabled",
  "formNoValidate",
  "hidden",
  "inert",
  "loop",
  "multiple",
  "muted",
  "noModule",
  "noValidate",
  "open",
  "playsInline",
  "readOnly",
  "required",
  "reversed",
  "selected",
])
const boolStringAttributes = new Set(["contentEditable", "draggable", "spellCheck", "translate"])
const aliases: Readonly<Record<string, string>> = { className: "class", htmlFor: "for", acceptCharset: "accept-charset", httpEquiv: "http-equiv" }
const voidTags = new Set(["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"])
const unsupportedTags = new Set(["svg", "math", "template", "iframe", "object", "dialog", "noscript", "slot", "select", "script", "base"])

const fromNode = (node: Node): CssSite => {
  const file = node.getSourceFile()
  return { file: file.fileName.startsWith("/") ? file.fileName.slice(1) : file.fileName, line: lineOf(file, node) }
}

const hostName = (key: string): string => {
  if (key.startsWith("--")) return key
  let name = key.startsWith("ms") && key[2] !== undefined && key[2] === key[2].toUpperCase() ? "-" : ""
  for (const ch of key) name += ch >= "A" && ch <= "Z" ? `-${ch.toLowerCase()}` : ch
  return name
}

const cssStyle = (value: Value, state: State, input: RenderAssignment, at: Node): string => {
  const props = value.kind === "record" ? state.heap.get(value.id) : undefined
  if (props === undefined || props.open !== undefined) throw new JsxLayoutGap(at, "JSX style needs a closed, resolved CSS declaration object.")
  const result: string[] = []
  for (const [key, field] of props.fields) {
    if (field.accessor) throw new JsxLayoutGap(field.node, "A JSX style accessor needs its commit-time evaluation.")
    const raw = scalarValue(field.value, input, field.node)
    if (raw === null || typeof raw === "boolean" || raw === "") continue
    if (typeof raw === "bigint" || (typeof raw === "number" && !Number.isFinite(raw)))
      throw new JsxLayoutGap(field.node, "The JSX style value is outside browser CSSOM numeric coercion.")
    const name = hostName(key)
    if (!key.startsWith("--") && key.includes("-")) throw new JsxLayoutGap(field.node, `The React style key '${key}' needs CSSOM property assignment semantics.`)
    const rendered = typeof raw === "number" && raw !== 0 && !unitless.has(key) && !key.startsWith("--") ? `${raw}px` : String(raw)
    const nameTokens = tokenizeCss(name)
    const valueTokens = tokenizeCss(rendered)
    if (
      nameTokens.length !== 1 ||
      nameTokens[0]?.kind !== "ident" ||
      nameTokens[0].value !== name ||
      topLevelIndex(valueTokens, 0, (token) => [";", "!", "}", "{"].some((ch) => isSymbol(token, ch))) >= 0
    ) {
      throw new JsxLayoutGap(field.node, `The JSX style value of '${key}' needs CSSOM declaration assignment.`)
    }
    result.push(`${name}:${rendered};`)
  }
  return result.join("")
}

const scalarValue = (value: Value, input: RenderAssignment, at: Node): string | number | bigint | boolean | null => {
  if (value.kind === "null" || value.kind === "undefined") return null
  if (value.kind === "scalar") {
    const result = evaluate(value.term, input.values)
    if (result !== undefined) return result
  }
  throw new JsxLayoutGap(at, "A mounted HTML attribute or style value needs unresolved JavaScript coercion.")
}

const elementAttrs = (element: Element, state: State, input: RenderAssignment, events: Set<string>): Map<string, string> => {
  const { props, node } = element
  if (props.open !== undefined) throw new JsxLayoutGap(node, "Unresolved JSX spread properties can change the mounted DOM and CSS cascade.")
  const attrs = new Map<string, string>()
  for (const [name, field] of props.fields) {
    if (["children", "key", "suppressHydrationWarning", "suppressContentEditableWarning"].includes(name)) continue
    if (field.accessor) throw new JsxLayoutGap(field.node, "A JSX attribute accessor needs its commit-time evaluation.")
    if (field.value.kind === "undefined" || field.value.kind === "null") continue
    if (name === "style") {
      const css = cssStyle(field.value, state, input, field.node)
      if (css !== "") attrs.set("style", css)
      continue
    }
    if (name === "ref" || name === "dangerouslySetInnerHTML" || name === "precedence" || name === "is")
      throw new JsxLayoutGap(field.node, `JSX '${name}' needs host commit semantics.`)
    if (name.startsWith("on")) {
      events.add(name)
      continue
    }
    const value = scalarValue(field.value, input, field.node)
    const attribute = aliases[name] ?? name.toLowerCase()
    if (name === "download" || name === "capture") {
      if (value !== false) attrs.set(attribute, value === true ? "" : String(value))
    } else if (boolAttributes.has(name)) {
      if (value) attrs.set(attribute, "")
    } else if (typeof value !== "boolean" || boolStringAttributes.has(name) || name.startsWith("aria-") || name.startsWith("data-")) {
      attrs.set(attribute, String(value))
    }
  }
  return attrs
}

export interface JsxDocument extends CssDocument {
  readonly inputs: RenderAssignment["inputs"]
  readonly entryLine: number
  readonly events: ReadonlySet<string>
}

export const mountJsxDocument = (
  owner: string,
  entry: Node,
  output: readonly Rendered[],
  state: State,
  input: RenderAssignment,
  sheets: readonly CssSource[],
  files: ReadonlyMap<string, CssSource>
): JsxDocument | undefined => {
  if (!output.some((item) => item.kind === "element" || item.kind === "gap")) return undefined
  if (state.uncertain !== undefined || state.effectsUnknown !== undefined) throw new JsxLayoutGap(entry, state.effectsUnknown ?? state.uncertain!)
  const elements: DocumentElement[] = []
  const text = new Map<DocumentElement, DocumentText[]>()
  const styles = [...sheets]
  const events = new Set<string>()
  const site = fromNode(entry)
  const allocate = (tag: string, attrs: ReadonlyMap<string, string>, at: CssSite, parent?: DocumentElement): DocumentElement => {
    if (elements.length >= 4096) throw new JsxLayoutGap(entry, "JSX rendering exceeded 4096 mounted HTML elements.")
    const previous = parent?.children.at(-1)
    const node: DocumentElement = {
      ...at,
      tag,
      attributes: attrs,
      children: [],
      order: elements.length,
      ...(parent === undefined ? {} : { parent }),
      ...(previous === undefined ? {} : { previous }),
    }
    elements.push(node)
    parent?.children.push(node)
    return node
  }
  const tagOf = (item: Extract<Rendered, { kind: "element" }>): string => {
    const value = scalarValue(item.element.target, input, item.element.node)
    if (typeof value !== "string" || unsupportedTags.has(value) || value.includes("-") || value.includes(":"))
      throw new JsxLayoutGap(item.element.node, `Mounted JSX target '${String(value)}' needs foreign, interactive, or generated DOM semantics.`)
    return value
  }
  const placeText = (parent: DocumentElement, term: Extract<Rendered, { kind: "text" }>): void => {
    const value = evaluate(term.value, input.values)
    if (value === undefined) throw new JsxLayoutGap(term.at, "A mounted JSX text term could not be replayed.")
    const existing = text.get(parent) ?? []
    existing.push({ beforeChild: parent.children.length, line: fromNode(term.at).line, value: String(value) })
    text.set(parent, existing)
  }
  const place = (item: Rendered, parent?: DocumentElement): DocumentElement | undefined => {
    if (item.kind === "gap") throw new JsxLayoutGap(item.at, item.reason)
    if (item.kind === "text") {
      if (parent === undefined) throw new JsxLayoutGap(item.at, "A document root cannot be a JSX text value.")
      placeText(parent, item)
      return undefined
    }
    const { element, children } = item
    const tag = tagOf(item)
    const attrs = elementAttrs(element, state, input, events)
    if (voidTags.has(tag) && children.length > 0) throw new JsxLayoutGap(element.node, `Void HTML element <${tag}> has JSX children.`)
    if ((tag === "html" && parent !== undefined) || ((tag === "head" || tag === "body") && parent?.tag !== "html"))
      throw new JsxLayoutGap(element.node, `JSX <${tag}> needs a valid document insertion context.`)
    const node = allocate(tag, attrs, fromNode(element.node), parent)
    for (const child of children) place(child, node)
    const media = attrs.get("media")
    const mediaConstraint = media === undefined || media === "" ? {} : { media }
    if (tag === "style" && (attrs.get("type") ?? "text/css").toLowerCase() === "text/css") {
      if (node.children.length > 0) throw new JsxLayoutGap(element.node, "A JSX stylesheet has non-text children.")
      styles.push({ filePath: node.file, source: "\n".repeat(node.line - 1) + (text.get(node) ?? []).map(({ value }) => value).join(""), ...mediaConstraint })
    }
    if (tag === "link" && attrs.get("rel")?.toLowerCase() === "stylesheet") {
      const href = attrs.get("href")
      const resolved = href === undefined ? undefined : resolveCssPath(node.file, href)
      const stylesheet = resolved === undefined ? undefined : files.get(resolved)
      if (stylesheet === undefined || attrs.has("disabled")) throw new JsxLayoutGap(element.node, `Stylesheet '${href ?? ""}' needs a known active stylesheet in the snapshot.`)
      styles.push({ ...stylesheet, ...mediaConstraint })
    }
    return node
  }
  const first = output[0]
  const fullDocument = output.length === 1 && first?.kind === "element" && tagOf(first) === "html"
  let root: DocumentElement
  let body: DocumentElement
  if (fullDocument) {
    root = place(first)!
    const bodies = root.children.filter((node) => node.tag === "body")
    if (bodies.length !== 1 || root.children.some((node) => node.tag !== "body" && node.tag !== "head"))
      throw new JsxLayoutGap(first.element.node, "The JSX document root needs one body and only head/body children.")
    body = bodies[0]!
  } else {
    root = allocate("html", new Map(), site)
    allocate("head", new Map(), site, root)
    body = allocate("body", new Map(), site, root)
    for (const item of output) place(item, body)
  }
  return { file: owner, root, body, elements, text, textIsDecoded: true, sheets: styles, issues: [], inputs: input.inputs, entryLine: site.line, events }
}
