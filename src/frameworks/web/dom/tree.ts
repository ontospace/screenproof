import type { DocumentElement } from "../../../extract/css/document"
import type { MediaEnvironment } from "../../../extract/css/media"
import { matchDocumentSelector, parseSelectorList } from "../../../extract/css/selectors"
import { tokenizeCss, type CssSite } from "../../../extract/css/syntax"
import { DomNode, Unsupported, eventParents, inclusiveParents, label, type DomSnapshot, type InputDocument } from "./model"

const shadowable = new Set(["article", "aside", "blockquote", "body", "div", "footer", "h1", "h2", "h3", "h4", "h5", "h6", "header", "main", "nav", "p", "section", "span"])

export interface Mutation {
  readonly owner: DomNode
  readonly before: readonly DomNode[]
  readonly after: readonly DomNode[]
  readonly operation: string
}

export class DomTree {
  readonly document: DomNode
  readonly html: DomNode
  readonly head: DomNode
  readonly body: DomNode
  readonly top: DomNode[] = []
  readonly modal = new Set<DomNode>()
  readonly mutations: Mutation[] = []
  readonly effects: string[] = []
  readonly nodes = new Map<number, DomNode>()
  focused: DomNode | undefined
  revision = 0
  constructor(
    readonly input: InputDocument,
    readonly environment: MediaEnvironment
  ) {
    const site = { file: input.path, line: 1 }
    this.document = this.make("#document", site, "document")
    if (input.html !== undefined) {
      const copy = (element: DocumentElement, parent: DomNode): DomNode => {
        const node = this.make(element.tag, element)
        for (const [key, value] of element.attributes) node.attrs.set(key, value)
        this.insert(parent, node)
        for (const child of element.children) {
          const mode = child.attributes.get("shadowrootmode")
          if (child.tag === "template" && (mode === "open" || mode === "closed") && node.shadow === undefined) {
            const root = this.attach(node, mode, child)
            for (const member of child.children) copy(member, root)
          } else if (child.tag !== "template") copy(child, node)
        }
        return node
      }
      this.html = copy(input.html.root, this.document)
      this.head = this.html.children.find((item) => item.tag === "head")!
      this.body = this.html.children.find((item) => item.tag === "body")!
    } else {
      this.html = this.make("html", site)
      this.head = this.make("head", site)
      this.body = this.make("body", site)
      this.insert(this.document, this.html)
      this.insert(this.html, this.head)
      this.insert(this.html, this.body)
    }
    this.effects.length = 0
    this.mutations.length = 0
  }

  make(tag: string, site: CssSite, kind: DomNode["kind"] = "element", mode?: "open" | "closed", host?: DomNode): DomNode {
    const node = new DomNode(this.nodes.size + 1, tag.toLowerCase(), kind, site, mode, host)
    this.nodes.set(node.id, node)
    return node
  }

  dumpEffect(effect: string): void {
    this.revision += 1
    this.effects.push(effect)
  }

  private mutation(owner: DomNode, before: readonly DomNode[], action: string): void {
    this.mutations.push({ owner, before, after: [...owner.children], operation: action })
    this.dumpEffect(action)
  }

  insert(owner: DomNode, child: DomNode, before?: DomNode): void {
    if (before !== undefined && before.parent !== owner) throw new Unsupported(owner.site, "Insertion reference is not a child of the receiver.")
    if (child === before) return
    if (owner.kind === "shadow" && child.tag === "slot") throw new Unsupported(child.site, "Shadow slot assignment needs a flat-tree projection.")
    if (eventParents(owner, true).includes(child) || child.kind !== "element") throw new Unsupported(owner.site, "Insertion would raise a DOM exception.")
    this.detach(child, false)
    const old = [...owner.children]
    child.parent = owner
    const index = before === undefined ? owner.children.length : owner.children.indexOf(before)
    owner.children.splice(index, 0, child)
    this.mutation(owner, old, `insert ${label(child)} into ${label(owner)} at ${index}`)
  }

  detach(node: DomNode, clearState = true): void {
    const owner = node.parent
    if (owner === undefined) return
    const before = [...owner.children]
    owner.children.splice(owner.children.indexOf(node), 1)
    node.parent = undefined
    if (clearState) {
      for (const layer of [...this.top]) if (eventParents(layer, true).includes(node)) this.hideTop(layer)
      if (this.focused && eventParents(this.focused, true).includes(node)) this.focused = undefined
    }
    this.mutation(owner, before, `remove ${label(node)} from ${label(owner)}`)
  }

  attr(node: DomNode, key: string, value: string | undefined): void {
    if (node.attrs.get(key) === value) return
    if (value === undefined) node.attrs.delete(key)
    else node.attrs.set(key, value)
    this.dumpEffect(`${label(node)} attribute ${key} = ${String(value)}`)
  }

  attach(node: DomNode, mode: "open" | "closed", site: CssSite): DomNode {
    if (node.shadow !== undefined || (!shadowable.has(node.tag) && !node.tag.includes("-"))) throw new Unsupported(site, "attachShadow would raise a DOM exception.")
    const root = this.make("#shadow-root", site, "shadow", mode, node)
    node.shadow = root
    this.dumpEffect(`attach ${mode} shadow to ${label(node)}`)
    return root
  }

  connected(node: DomNode): boolean {
    return eventParents(node, true).at(-1) === this.document
  }

  descendants(node: DomNode, shadow = false): DomNode[] {
    const out: DomNode[] = []
    const walk = (parent: DomNode): void => {
      for (const child of parent.children) {
        out.push(child)
        walk(child)
      }
      if (shadow && parent.shadow !== undefined) walk(parent.shadow)
    }
    walk(node)
    return out
  }

  showTop(node: DomNode, modal: boolean): void {
    if (!this.connected(node)) throw new Unsupported(node.site, "The top-layer element is not connected to the document.")
    if (this.top.includes(node)) return
    const openPopover = (candidate: DomNode): boolean => !this.modal.has(candidate) && candidate.attrs.get("popover")?.toLowerCase() !== "manual"
    const popoverMode = node.attrs.get("popover")?.toLowerCase()
    if (modal || popoverMode !== "manual") {
      const related = new Set(eventParents(node, true))
      for (const candidate of [...this.top].reverse()) {
        if (!openPopover(candidate)) continue
        if (related.has(candidate)) break
        if (!modal && popoverMode === "hint" && candidate.attrs.get("popover")?.toLowerCase() !== "hint") continue
        this.hideTop(candidate)
      }
    }
    if (modal) {
      this.modal.add(node)
      this.attr(node, "open", "")
    }
    this.top.push(node)
    this.dumpEffect(`show top-layer ${label(node)}`)
  }

  hideTop(node: DomNode): void {
    const at = this.top.indexOf(node)
    if (at < 0) return
    this.top.splice(at, 1)
    if (this.modal.delete(node)) this.attr(node, "open", undefined)
    this.dumpEffect(`hide top-layer ${label(node)}`)
  }

  snapshot(markers: ReadonlyMap<string, string> = new Map(), hover?: DomNode): DomSnapshot {
    const view = new Map<DomNode, DocumentElement>()
    const nodes = new Map<DocumentElement, DomNode>()
    const hovered = new Set(hover === undefined ? [] : eventParents(hover, true))
    let order = 0
    const convert = (node: DomNode, parent?: DocumentElement): DocumentElement => {
      const attributes = new Map(node.attrs)
      const mark = (key: string, enabled: boolean): void => {
        const attribute = markers.get(key)
        if (attribute !== undefined && enabled) attributes.set(attribute, "")
      }
      mark("hover", hovered.has(node))
      mark("open", node.attrs.has("open"))
      mark("modal", this.modal.has(node))
      mark("popover-open", this.top.includes(node) && !this.modal.has(node))
      const last = parent?.children.at(-1)
      const next: DocumentElement = {
        tag: node.tag,
        ...node.site,
        attributes,
        children: [],
        order: order++,
        ...(parent === undefined ? {} : { parent }),
        ...(last === undefined ? {} : { previous: last }),
      }
      view.set(node, next)
      nodes.set(next, node)
      for (const child of node.children) next.children.push(convert(child, next))
      if (node.shadow !== undefined) convert(node.shadow)
      return next
    }
    convert(this.document)
    for (const node of this.nodes.values()) if (node.parent === undefined && node.kind === "element" && !view.has(node)) convert(node)
    return {
      root: view.get(this.html)!,
      tree: view,
      nodes,
      connected: this.descendants(this.document, true),
      top: [...this.top],
      modal: this.top.findLast((item) => this.modal.has(item)),
      focused: this.focused,
      environment: this.environment,
      ...(hover === undefined ? {} : { hover }),
    }
  }

  select(receiver: DomNode, selector: string, mode: "first" | "all" | "closest" | "matches", site: CssSite): DomNode[] {
    const selectors = parseSelectorList(tokenizeCss(selector))
    if (selectors.length === 0) throw new Unsupported(site, "Empty selectors require DOM exception modeling.")
    const state = this.snapshot()
    const candidates = mode === "closest" ? inclusiveParents(receiver) : mode === "matches" ? [receiver] : this.descendants(receiver)
    const matched: DomNode[] = []
    for (const item of candidates) {
      const element = state.tree.get(item)
      if (element === undefined) throw new Unsupported(site, "Selectors on detached DOM trees are outside this projection.")
      const matches = selectors.map((query) => matchDocumentSelector(query, element, state.focused === undefined ? undefined : state.tree.get(state.focused)).value)
      if (matches.includes(true)) {
        matched.push(item)
        if (mode !== "all") return matched
      } else if (matches.includes(undefined)) throw new Unsupported(site, `Selector '${selector}' requires an unmodeled selector feature.`)
    }
    return matched
  }
}
