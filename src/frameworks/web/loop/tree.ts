import type { Node } from "typescript"
import { readCssDocument, type CssDocument, type DocumentElement } from "../../../extract/css/document"
import { matchDocumentSelector, parseSelectorList, selectorHasKnownSyntax } from "../../../extract/css/selectors"
import { tokenizeCss } from "../../../extract/css/syntax"
import { Opaque } from "../storage/model"
import { ListValue, ScriptThrow, scalar, string, truth, type Run, type Value } from "../storage/values"
import { LoopDataset, LoopElement, LoopEvent, LoopStyle, LoopTarget } from "./dom-values"
import type { LoopEvents } from "./events"
import type { LoopObservers } from "./observers"
import type { LoopVm } from "./vm"
import type { LoopStyles } from "./styles"

const formControls = ["input", "button", "select", "textarea", "option", "fieldset"]
const focusable = ["input", "button", "select", "textarea", "a"]

export class LoopTree {
  readonly html: LoopElement
  readonly body: LoopElement
  readonly head: LoopElement
  focusTarget?: LoopElement
  styles?: LoopStyles
  styleAnchor?: Node
  version = 0

  constructor(
    readonly vm: LoopVm,
    readonly events: LoopEvents,
    readonly observers: LoopObservers,
    readonly id: () => number,
    parsed?: CssDocument
  ) {
    const mapping = new Map<DocumentElement, LoopElement>()
    const convert = (entry: DocumentElement): LoopElement => {
      const prior = mapping.get(entry)
      if (prior !== undefined) return prior
      const element = this.make(entry.tag)
      mapping.set(entry, element)
      for (const [key, value] of entry.attributes) element.attrs.set(key, value)
      element.style.setInline(entry.attributes.get("style") ?? "")
      const text = parsed?.text?.get(entry) ?? []
      for (let index = 0; index <= entry.children.length; index += 1) {
        for (const item of text)
          if (item.beforeChild === index && item.value.length > 0) {
            const node = this.make("#text")
            node.text = item.value
            this.insertBare(element, node)
          }
        const child = entry.children[index]
        if (child !== undefined) this.insertBare(element, convert(child))
      }
      return element
    }
    if (parsed === undefined) {
      this.html = this.make("html")
      this.head = this.make("head")
      this.body = this.make("body")
      this.insertBare(this.html, this.head)
      this.insertBare(this.html, this.body)
    } else {
      this.html = convert(parsed.root)
      this.body = convert(parsed.body)
      this.head = this.html.children.find((element) => element.tag === "head") ?? this.make("head")
      if (this.head.parent === undefined) this.insertBare(this.html, this.head)
    }
    this.html.parent = events.document
  }

  make(tag: string): LoopElement {
    return new LoopElement(this.id(), tag.toLowerCase())
  }

  private insertBare(parent: LoopElement, child: LoopElement): void {
    parent.children.push(child)
    child.parent = parent
  }

  descendants(root = this.html): LoopElement[] {
    return [root, ...root.children.flatMap((child) => this.descendants(child))]
  }

  idElement(name: string): LoopElement | undefined {
    return this.descendants().find((item) => name !== "" && item.attrs.get("id") === name)
  }

  query(selector: string, node: Node, root = this.html, includeRoot = true): LoopElement[] {
    const parsed = parseSelectorList(tokenizeCss(selector))
    if (parsed.length === 0 || parsed.some((item) => !selectorHasKnownSyntax(item))) throw new Opaque(node, "Selector matching needs supported DOM selector semantics.")
    const projected = this.cssNodes(node, root)
    const focused = this.focusTarget === undefined ? undefined : projected.get(this.focusTarget)
    return this.descendants(root).filter((element) => {
      if ((element === root && !includeRoot) || element.tag === "#text") return false
      const item = projected.get(element)!
      const matches = parsed.map((entry) => matchDocumentSelector(entry, item, focused).value)
      if (matches.includes(true)) return true
      if (matches.includes(undefined)) throw new Opaque(node, "The DOM selector depends on unavailable dynamic state.")
      return false
    })
  }

  cssNodes(node: Node, root = this.html): ReadonlyMap<LoopElement, DocumentElement> {
    let tree = root
    while (tree.parent instanceof LoopElement) tree = tree.parent
    const projected = new Map<LoopElement, DocumentElement>()
    const convert = (element: LoopElement, parent?: DocumentElement): void => {
      if (element.tag === "#text") return
      const previous = parent?.children.at(-1)
      const item: DocumentElement = {
        file: this.vm.site(node).file,
        line: this.vm.site(node).line,
        order: projected.size,
        tag: element.tag,
        attributes: element.attrs,
        children: [],
        ...(parent === undefined ? {} : { parent }),
        ...(previous === undefined ? {} : { previous }),
      }
      projected.set(element, item)
      parent?.children.push(item)
      for (const child of element.children) convert(child, item)
    }
    convert(tree)
    return projected
  }

  private style(element: LoopElement, property: "display" | "visibility" | "pointer-events"): string | undefined {
    if (this.styles !== undefined && this.styleAnchor !== undefined && element.linked) return this.styles.read(this, element, property, this.styleAnchor)
    if (property === "display") return element.style.declarations.get(property)
    for (let item: LoopTarget | undefined = element; item instanceof LoopElement; item = item.parent) {
      const value = item.style.declarations.get(property)
      if (value !== undefined && value !== "inherit" && value !== "unset") return value
    }
    return undefined
  }

  hidden(element: LoopElement): boolean {
    for (let item: LoopTarget | undefined = element; item instanceof LoopElement; item = item.parent)
      if (item.attrs.has("hidden") || this.style(item, "display") === "none") return true
    const visibility = this.style(element, "visibility")
    return visibility === "hidden" || visibility === "collapse" || (element.tag === "input" && element.attrs.get("type")?.toLowerCase() === "hidden")
  }

  inert(element: LoopElement): boolean {
    for (let item: LoopTarget | undefined = element; item instanceof LoopElement; item = item.parent) if (item.attrs.has("inert")) return true
    return false
  }

  enabled(element: LoopElement): boolean {
    if (!formControls.includes(element.tag)) return true
    if (element.attrs.has("disabled")) return false
    for (let parent = element.parent; parent instanceof LoopElement; parent = parent.parent) {
      if (parent.tag !== "fieldset" || !parent.attrs.has("disabled")) continue
      const legend = parent.children.find((child) => child.tag === "legend")
      if (legend === undefined || !this.descendants(legend).includes(element)) return false
    }
    return true
  }

  pointerEligible(element: LoopElement): boolean {
    if (!element.linked || this.hidden(element) || this.inert(element) || !this.enabled(element)) return false
    return this.style(element, "pointer-events") !== "none" && this.style(element, "display") !== "contents"
  }

  canFocus(element: LoopElement): boolean {
    return (
      element.linked &&
      !this.hidden(element) &&
      !this.inert(element) &&
      this.enabled(element) &&
      (element.attrs.has("tabindex") || (focusable.includes(element.tag) && (element.tag !== "a" || element.attrs.has("href"))))
    )
  }

  *focus(next: LoopElement | undefined, native = false): Run<void> {
    if (next !== undefined && !this.canFocus(next)) return
    const previous = this.focusTarget
    if (previous === next) return
    this.focusTarget = next
    this.version += 1
    const realm = this.vm.loop.realm
    if (previous !== undefined) {
      const blur = new LoopEvent("blur", false, false, true)
      blur.setProperty("relatedTarget", next ?? scalar(null))
      yield* this.events.dispatch(previous, blur, realm, native)
      const out = new LoopEvent("focusout", true, false, true)
      out.setProperty("relatedTarget", next ?? scalar(null))
      yield* this.events.dispatch(previous, out, realm, native)
    }
    if (next !== undefined && next.linked && !this.vm.loop.stopped) {
      const focus = new LoopEvent("focus", false, false, true)
      focus.setProperty("relatedTarget", previous ?? scalar(null))
      yield* this.events.dispatch(next, focus, realm, native)
      const inside = new LoopEvent("focusin", true, false, true)
      inside.setProperty("relatedTarget", previous ?? scalar(null))
      yield* this.events.dispatch(next, inside, realm, native)
    }
  }

  remove(element: LoopElement): void {
    const parent = element.parent
    if (!(parent instanceof LoopElement)) return
    this.observers.preserveSubtree(parent, element)
    parent.children.splice(parent.children.indexOf(element), 1)
    this.version += 1
    element.parent = undefined
    if (this.focusTarget !== undefined && !this.focusTarget.linked) this.focusTarget = undefined
    this.observers.mutation({ kind: "childList", target: parent, removed: [element] })
    this.observers.resized(element)
  }

  append(parent: LoopElement, child: LoopElement): void {
    if (this.descendants(child).includes(parent)) throw new ScriptThrow(undefined, "HierarchyRequestError", "An element cannot become its own ancestor.")
    this.remove(child)
    this.insertBare(parent, child)
    this.version += 1
    this.observers.mutation({ kind: "childList", target: parent, added: [child] })
    this.observers.resized(child)
  }

  setAttribute(element: LoopElement, name: string, value: string | undefined): void {
    const key = name.toLowerCase()
    const old = element.attrs.get(key)
    if (value === undefined) {
      if (old === undefined) return
      element.attrs.delete(key)
    } else element.attrs.set(key, value)
    if (key === "style") element.style.setInline(value ?? "")
    this.version += 1
    this.observers.mutation({ kind: "attributes", target: element, name: key, old })
    if (["hidden", "style", "class"].includes(key)) this.observers.resized(element)
  }

  setStyle(style: LoopStyle, key: string, value: string, node: Node): void {
    const property = key === "cssFloat" ? "float" : [...key].map((ch) => (ch >= "A" && ch <= "Z" ? "-" + ch.toLowerCase() : ch)).join("")
    if (
      ![
        "width",
        "height",
        "display",
        "visibility",
        "color",
        "background",
        "opacity",
        "css-text",
        "box-sizing",
        "max-width",
        "min-width",
        "max-height",
        "min-height",
        "padding",
        "border",
        "pointer-events",
        "transform",
        "overflow",
        "writing-mode",
        "aspect-ratio",
      ].includes(property)
    )
      throw new Opaque(node, "The CSS declaration requires computed-style behavior outside the local box projection.")
    if (property === "css-text") {
      this.setAttribute(style.element, "style", value)
      return
    }
    const old = style.element.attrs.get("style")
    const previous = style.declarations.get(property)
    if (previous === value || (previous === undefined && value === "")) return
    if (value === "") style.declarations.delete(property)
    else style.declarations.set(property, value)
    style.element.attrs.set("style", style.inline)
    this.version += 1
    this.observers.mutation({ kind: "attributes", target: style.element, name: "style", old })
    this.observers.resized(style.element)
  }

  content(element: LoopElement): string {
    if (element.tag === "#text") return element.text
    return element.children.map((child) => this.content(child)).join("")
  }

  setText(element: LoopElement, value: string): void {
    if (element.tag === "#text") {
      const old = element.text
      element.text = value
      this.observers.mutation({ kind: "characterData", target: element, old })
      return
    }
    const removed = element.children.splice(0)
    this.version += 1
    for (const child of removed) {
      this.observers.preserveSubtree(element, child)
      child.parent = undefined
    }
    const added: LoopElement[] = []
    if (value !== "") {
      const child = this.make("#text")
      child.text = value
      this.insertBare(element, child)
      added.push(child)
    }
    if (this.focusTarget !== undefined && !this.focusTarget.linked) this.focusTarget = undefined
    if (removed.length > 0 || added.length > 0) this.observers.mutation({ kind: "childList", target: element, added, removed })
    this.observers.resized(element)
  }

  setHtml(element: LoopElement, text: string, node: Node): void {
    const parsed = readCssDocument({ filePath: "fragment.html", source: "<!doctype html><html><head></head><body>" + text + "</body></html>" }, new Map(), {
      allowInlineStyle: true,
      collectText: true,
    })
    if (parsed === undefined || parsed.issues.length > 0) throw new Opaque(node, "Dynamic HTML requires an ordinary inert HTML subtree.")
    const materialize = (entry: DocumentElement): LoopElement => {
      const projected = this.make(entry.tag)
      for (const [key, value] of entry.attributes) projected.attrs.set(key, value)
      projected.style.setInline(entry.attributes.get("style") ?? "")
      const chunks = parsed.text?.get(entry) ?? []
      for (let index = 0; index <= entry.children.length; index += 1) {
        for (const item of chunks)
          if (item.beforeChild === index && item.value.length > 0) {
            const child = this.make("#text")
            child.text = item.value
            this.insertBare(projected, child)
          }
        const child = entry.children[index]
        if (child !== undefined) this.insertBare(projected, materialize(child))
      }
      return projected
    }
    const subtree = materialize(parsed.body)
    const removed = element.children.splice(0)
    this.version += 1
    for (const child of removed) {
      this.observers.preserveSubtree(element, child)
      child.parent = undefined
    }
    for (const child of subtree.children) this.insertBare(element, child)
    if (this.focusTarget !== undefined && !this.focusTarget.linked) this.focusTarget = undefined
    if (removed.length > 0 || subtree.children.length > 0) this.observers.mutation({ kind: "childList", target: element, added: subtree.children, removed })
    this.observers.resized(element)
  }

  get(element: LoopElement, key: string, node: Node): Value | undefined {
    switch (key) {
      case "tagName":
      case "nodeName":
        return scalar(element.tag === "#text" ? "#text" : element.tag.toUpperCase())
      case "style":
        return element.style
      case "dataset":
        return element.dataset
      case "isConnected":
        return scalar(element.linked)
      case "textContent":
      case "innerText":
        return scalar(this.content(element))
      case "nodeValue":
      case "data":
        return scalar(element.tag === "#text" ? element.text : null)
      case "parentNode":
        return element.parent ?? scalar(null)
      case "parentElement":
        return element.parent instanceof LoopElement ? element.parent : scalar(null)
      case "children":
        return new ListValue(element.children.filter((child) => child.tag !== "#text"))
      case "childNodes":
        return new ListValue([...element.children])
      case "firstChild":
        return element.children[0] ?? scalar(null)
      case "firstElementChild":
        return element.children.find((child) => child.tag !== "#text") ?? scalar(null)
      case "hidden":
      case "inert":
      case "disabled":
        return scalar(element.attrs.has(key))
      case "value":
        return scalar(element.attrs.get("value") ?? "")
      case "id":
      case "className":
      case "href":
        return scalar(element.attrs.get(key === "className" ? "class" : key) ?? "")
      case "clientWidth":
      case "offsetWidth":
        return scalar(this.observers.size(element, node)[0])
      case "clientHeight":
      case "offsetHeight":
        return scalar(this.observers.size(element, node)[1])
      default:
        return undefined
    }
  }

  set(element: LoopElement, key: string, value: Value, node: Node): boolean {
    switch (key) {
      case "id":
      case "className":
      case "href":
        this.setAttribute(element, key === "className" ? "class" : key, string(value, node))
        return true
      case "textContent":
      case "innerText":
        this.setText(element, string(value, node))
        return true
      case "nodeValue":
      case "data":
        if (element.tag !== "#text") return false
        this.setText(element, string(value, node))
        return true
      case "innerHTML":
        this.setHtml(element, string(value, node), node)
        return true
      case "value":
        element.setProperty(key, scalar(string(value, node)))
        return true
      case "hidden":
      case "inert":
      case "disabled":
        this.setAttribute(element, key, truth(value, node) ? "" : undefined)
        return true
      default:
        return false
    }
  }

  pointerTargets(): LoopElement[] {
    return this.descendants().filter(
      (element) =>
        this.pointerEligible(element) &&
        (focusable.includes(element.tag) ||
          element.listeners.some((listener) => !listener.removed && ["click", "pointerdown", "mousedown", "pointerup", "mouseup"].includes(listener.event)))
    )
  }

  fingerprint(value: object): readonly unknown[] | undefined {
    if (value instanceof LoopElement)
      return [value.id, value.tag, value.parent, value.children, [...value.attrs], value.text, value.style, this.events.fingerprint(value), [...value.properties]]
    if (value instanceof LoopStyle) return [value.element, [...value.declarations]]
    if (value instanceof LoopDataset) return [value.element]
    if (value instanceof LoopTarget) return [value.id, this.events.fingerprint(value), [...value.properties]]
    return undefined
  }
}
