import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import { readCssDocument, type CssDocument, type DocumentElement } from "../../../extract/css/document"
import { ElementValue } from "../nav/elements"
import { EventTargetValue, EventValue } from "../nav/events"
import { Boundary } from "../nav/model"
import { Native, RecordValue, VirtualElement, asPrimitive, type Value } from "../nav/values"
import type { VM } from "../nav/vm"
import { parseCsp, type PolicyContainer } from "./csp"
import { resolvedUrl } from "./network"
import { webError, SANDBOX, type PolicySink, type Site, type SiteOf } from "./model"
import type { PolicyOptions } from "./options"
import { capabilityCheck, childSandbox, frameCheck, permits, sandboxLayers, type Layers } from "./sandbox"
import { TrustedTypes, TrustedValue } from "./trusted"

export class Element extends ElementValue {
  html: string | undefined = ""
  text: string | undefined = ""
  frame: Realm | undefined
  sourceSite: Node | undefined
  navigation = 0

  constructor(
    tag: string,
    id: number,
    site: Site,
    readonly owner: Realm
  ) {
    super(tag, id, site)
  }
}

export class Realm {
  readonly window: EventTargetValue
  readonly document: Element
  readonly html: Element
  readonly head: Element
  readonly body: Element
  readonly location = new RecordValue("Location")
  readonly trusted: TrustedTypes

  constructor(
    dom: PolicyTree,
    readonly policy: PolicyContainer | undefined,
    readonly layers: Layers | undefined,
    readonly url: URL | undefined,
    readonly origin: string | undefined,
    readonly child: boolean,
    readonly opener: EventTargetValue | null,
    node: Node,
    proxy?: EventTargetValue,
    readonly parent?: Realm
  ) {
    this.window = proxy ?? new EventTargetValue("Window")
    this.document = dom.element("#document", this, node)
    this.html = dom.element("html", this, node)
    this.head = dom.element("head", this, node)
    this.body = dom.element("body", this, node)
    this.document.append(this.html)
    this.html.append(this.head)
    this.html.append(this.body)
    this.trusted = new TrustedTypes(dom.vm, dom.sink, policy, dom.options.supportsTypes, child || dom.options.noDefaultPolicy === true)
  }

  get baseUrl(): URL | undefined {
    if (this.url?.protocol === "about:" || this.url?.protocol === "data:") return this.parent?.baseUrl
    return this.url
  }
}

type EventSetter = (target: EventTargetValue, key: string, value: Value, node: Node) => void
type ActivationCall = (target: Element, api: string, node: Node) => Value

const contextualTags = new Set(["col", "colgroup", "head", "html", "option", "optgroup", "select", "table", "tbody", "td", "tfoot", "th", "thead", "tr", "textarea"])

const markupOf = (text: string, filePath: string): CssDocument | undefined =>
  readCssDocument({ filePath, source: `<!doctype html><html><head></head><body>${text}</body></html>` }, new Map(), { collectText: true, allowInlineStyle: true })

export const isSimpleTag = (name: string): boolean => name.length !== 0 && [...name].every((char) => "abcdefghijklmnopqrstuvwxyz0123456789-".includes(char))

export const markupValue = (value: Value, node: Node): string => (value instanceof TrustedValue ? value.text : String(asPrimitive(value, node)))

export const attributeText = (target: ElementValue, key: string): string | undefined => {
  const result = target.attrs.get(key)
  return typeof result === "string" ? result : undefined
}

export const readyEvents = new Set([
  "click",
  "input",
  "change",
  "keydown",
  "keyup",
  "mousedown",
  "mouseup",
  "pointerdown",
  "pointerup",
  "touchend",
  "load",
  "error",
  "pagehide",
  "pageshow",
  "unload",
  "beforeunload",
  "submit",
  "open",
  "close",
  "message",
])

export class PolicyTree {
  readonly root: Realm
  readonly realms = new Map<EventTargetValue, Realm>()
  readonly locations = new Map<RecordValue, Realm>()
  readonly top: EventTargetValue
  readonly topLocation: RecordValue
  private id = 0

  constructor(
    readonly vm: () => VM,
    readonly sink: PolicySink,
    readonly options: PolicyOptions,
    readonly site: SiteOf,
    readonly entry: Node,
    readonly events: EventSetter,
    readonly dispatch: (target: EventTargetValue, event: EventValue, node: Node) => boolean | Promise<boolean>,
    readonly activationApi: ActivationCall,
    readonly navigation: (target: Realm, href: string, node: Node) => void,
    markup?: CssDocument,
    readonly blob: (url: string) => string | undefined = () => undefined
  ) {
    const meta =
      markup?.elements.flatMap((element) =>
        element.parent?.tag === "head" && element.tag === "meta" && element.attributes.get("http-equiv")?.toLowerCase() === "content-security-policy"
          ? [element.attributes.get("content") ?? ""]
          : []
      ) ?? []
    const enforced = options.enforcedCsp === undefined ? undefined : parseCsp(options.enforcedCsp, true)
    const responseCsp = enforced === undefined ? undefined : [...enforced, ...parseCsp(options.reportOnlyCsp ?? [], false), ...parseCsp(meta, true, true)]
    const container: PolicyContainer | undefined = responseCsp === undefined ? undefined : { kind: "response", policies: responseCsp }
    const layers = sandboxLayers(options.sandboxLayers, enforced ?? [])
    const origin = layers !== undefined && !permits(layers, "SameOrigin") ? "null" : options.base?.origin
    this.root = this.register(new Realm(this, container, layers, options.base, origin, false, null, entry))
    this.top = options.nestedDocument ? new EventTargetValue("Window") : this.root.window
    this.topLocation = this.top === this.root.window ? this.root.location : new RecordValue("Location")
  }

  element(tag: string, owner: Realm, node: Node): Element {
    const value = new Element(tag, ++this.id, this.site(node), owner)
    value.originNode = node
    return value
  }

  private register(realm: Realm): Realm {
    this.realms.set(realm.window, realm)
    this.locations.set(realm.location, realm)
    return realm
  }

  get current(): Realm {
    return this.root
  }

  parents(target: EventTargetValue): readonly EventTargetValue[] {
    return target instanceof Element ? [...target.ancestors, ...(target.connected ? [target.owner.window] : [])] : []
  }

  realmAccess(realm: Realm, node: Node): void {
    if (realm === this.root) return
    if (realm.origin === undefined || this.root.origin === undefined) throw new Boundary("A frame's document origin is unavailable.", node)
    if (realm.origin === "null" || this.root.origin === "null" || realm.origin !== this.root.origin) throw webError("SecurityError")
  }

  popup(opener: Realm, url: URL, isolates: boolean, node: Node): Realm {
    const inherited = opener.layers !== undefined && permits(opener.layers, "PopupWithoutSandbox") ? [] : opener.layers
    const local = url.href === "about:blank"
    const policy = local && opener.policy ? { kind: "initiator" as const, inherited: opener.policy } : undefined
    const origin = inherited !== undefined && !permits(inherited, "SameOrigin") ? "null" : local ? opener.origin : url.origin
    return this.register(new Realm(this, policy, inherited, url, origin, true, isolates ? null : opener.window, node))
  }

  loadMarkup(markup: CssDocument, siteOf: (element: DocumentElement) => Node): void {
    const mounted = new Map<DocumentElement, Element>()
    for (const item of markup.elements) {
      if (item.tag === "html" || item.tag === "head" || item.tag === "body") {
        const target = item.tag === "html" ? this.root.html : item.tag === "head" ? this.root.head : this.root.body
        mounted.set(item, target)
        for (const [key, value] of item.attributes) target.attrs.set(key, value)
        if (item.tag === "body" && item.attributes.has("onunload")) {
          const node = siteOf(item)
          this.events(
            this.root.window,
            "unload",
            new Native("body unload content handler", async () => {
              throw new Boundary("Executing an inline unload body needs HTML event-handler compilation.", node)
            }),
            node
          )
        }
        continue
      }
      if (item.parent === undefined) continue
      const parent = mounted.get(item.parent)
      if (!parent || parent.tag === "template") continue
      const node = siteOf(item)
      const child = this.element(item.tag, this.root, node)
      for (const [key, value] of item.attributes) child.attrs.set(key, value)
      parent.append(child)
      parent.html = undefined
      parent.text = undefined
      child.html = undefined
      child.text = undefined
      mounted.set(item, child)
      if (child.tag === "iframe") this.prepareFrame(child, node)
    }
  }

  async mount(value: Value, target: Element = this.root.body): Promise<void> {
    if (Array.isArray(value)) {
      for (const child of value) await this.mount(child, target)
      return
    }
    if (!(value instanceof VirtualElement)) return
    if (!isSimpleTag(value.tag)) throw new Boundary("The JSX host tag cannot be lowered as an HTML element.", value.node)
    const child = this.element(value.tag, target.owner, value.node)
    for (const [key, attr] of value.props) {
      if (key === "key" || key === "children") continue
      if (key === "ref" || key === "dangerouslySetInnerHTML") throw new Boundary("React host refs and HTML injection need their framework update semantics.", value.node)
      if (key.startsWith("on") && readyEvents.has(key.slice(2).toLowerCase())) this.events(child, key.slice(2).toLowerCase(), attr, value.node)
      else if (attr != null && typeof attr !== "boolean") await this.attribute(child, key.toLowerCase(), attr, value.node)
      else if (attr === true) child.attrs.set(key.toLowerCase(), "")
    }
    target.append(child)
    this.afterConnect(child, value.node)
    for (const content of value.children) await this.mount(content, child)
  }

  private startFrame(frame: Element, node: Node): Realm {
    const parent = frame.owner
    const layer = childSandbox(parent.layers, attributeText(frame, "sandbox"))
    const policy = parent.policy ? { kind: "initiator" as const, inherited: parent.policy } : undefined
    const origin = layer === undefined ? undefined : permits(layer, "SameOrigin") ? parent.origin : "null"
    return this.register(new Realm(this, policy, layer, new URL("about:blank"), origin, true, null, node, frame.frame?.window, parent))
  }

  prepareFrame(frame: Element, node: Node): void {
    if (frame.frame === undefined) frame.frame = this.startFrame(frame, node)
    const srcdoc = attributeText(frame, "srcdoc")
    const src = attributeText(frame, "src")
    const location = srcdoc !== undefined ? new URL("about:srcdoc") : !src ? new URL("about:blank") : resolvedUrl(src, frame.owner.baseUrl ?? this.options.base, node)
    const navigation = ++frame.navigation
    const layer = childSandbox(frame.owner.layers, attributeText(frame, "sandbox"))
    const parent = frame.owner
    if (location.href === "about:blank") {
      frame.frame = this.startFrame(frame, node)
      frameCheck(this.sink, layer, this.options, location.href, frame.id, node)
      return
    }
    const local = srcdoc !== undefined || location.protocol === "data:" || location.protocol === "blob:" || location.href.startsWith("about:blank")
    const policy: PolicyContainer | undefined =
      local && parent.policy
        ? {
            kind: srcdoc !== undefined ? "srcdoc" : "initiator",
            inherited: parent.policy,
          }
        : undefined
    if (local) frameCheck(this.sink, layer, this.options, location.href, frame.id, node)
    else if (this.options.requireOpaqueFrameOrigin || this.options.requireBlockedFrameScripts)
      this.sink.issue(SANDBOX, node, "The frame response's CSP sandbox flags are unavailable.")
    this.vm().schedule.task("navigation", 0, `iframe navigation ${frame.id}`, async () => {
      if (!frame.connected || navigation !== frame.navigation) return
      const blob = location.protocol === "blob:" ? this.blob(location.href) : undefined
      if (location.protocol === "blob:" && blob === undefined) throw new Boundary("The local Blob document is unavailable or its object URL was revoked.", node)
      if (location.protocol === "data:" && (layer === undefined || permits(layer, "Scripts")))
        throw new Boundary("The data document requires a local script and message transition model.", node)
      const origin =
        (layer !== undefined && !permits(layer, "SameOrigin")) || location.protocol === "data:"
          ? "null"
          : layer === undefined
            ? undefined
            : srcdoc !== undefined || location.href.startsWith("about:blank")
              ? parent.origin
              : location.origin
      const nested = this.register(new Realm(this, policy, layer, location, origin, true, null, node, frame.frame?.window, parent))
      frame.frame = nested
      if (srcdoc !== undefined || blob !== undefined) this.fragment(nested.body, srcdoc ?? blob!, node, "replace", true)
      await this.dispatch(frame, new EventValue("load", false, false), node)
    })
  }

  protected afterConnect(target: Element, node: Node): void {
    if (!target.connected) return
    if (target.tag === "iframe") this.prepareFrame(target, target.sourceSite ?? node)
    else if (target.tag === "script" && (target.attrs.has("src") || target.text !== "")) {
      const layers = target.owner.layers
      if (layers !== undefined && !capabilityCheck(this.sink, layers, "Scripts", "script execution", node)) return
      throw new Boundary("Executing a dynamically connected script requires an available local script entry.", node)
    }
    for (const desc of target.children) if (desc instanceof Element) this.afterConnect(desc, node)
  }

  protected async attribute(target: Element, name: string, value: Value, node: Node): Promise<void> {
    if (name.startsWith("on")) throw new Boundary("Inline event-handler compilation is outside this document projection.", node)
    const trusted = target.owner.trusted
    const text =
      target.tag === "script" && name === "src"
        ? await trusted.apply(value, "ScriptUrl", "HTMLScriptElement src", node)
        : target.tag === "iframe" && name === "srcdoc"
          ? await trusted.apply(value, "Html", "HTMLIFrameElement srcdoc", node)
          : markupValue(value, node)
    target.attrs.set(name, text)
    if (target.tag === "iframe" && (name === "src" || name === "srcdoc" || name === "sandbox")) target.sourceSite = node
    if (target.tag === "iframe" && target.connected && (name === "src" || name === "srcdoc")) this.prepareFrame(target, node)
    if (target.tag === "script" && target.connected && name === "src") throw new Boundary("Changing a connected script URL requires its script-loading state.", node)
  }

  protected fragment(target: Element, input: string, node: Node, operation: "replace" | "append" | "prepend" | "before" | "after", activeDocument = false): void {
    const document = markupOf(input, target.site.file)
    if (!document || document.issues.some((issue) => !["<script> can change stylesheet or document state"].includes(issue)))
      throw new Boundary("The HTML fragment requires a tree-building or event-handler feature outside the local model.", node)
    if (document.elements.some((entry) => entry.tag === "script" && activeDocument)) {
      if (target.owner.layers === undefined) throw new Boundary("The nested document's script permission is unavailable.", node)
      if (capabilityCheck(this.sink, target.owner.layers, "Scripts", "nested document script execution", node))
        throw new Boundary("The nested script is outside the available local module graph.", node)
    }
    const sibling = operation === "before" || operation === "after"
    const container = sibling ? target.parent : target
    if (!(container instanceof Element)) return
    if (container.tag === "#document") throw webError("NoModificationAllowedError")
    if (
      contextualTags.has(container.tag) ||
      document.body.children.some((element) => contextualTags.has(element.tag)) ||
      document.elements.some((element) => element.parent?.tag === "p" && !["span", "a", "strong", "em", "b", "i", "small", "br"].includes(element.tag))
    )
      throw new Boundary("The fragment needs contextual HTML insertion, implied tags, or paragraph closure.", node)
    if (operation === "replace") for (const child of container.children.slice()) child.detach()
    const load = (markup: DocumentElement): Element => {
      const element = this.element(markup.tag, container.owner, node)
      for (const [key, value] of markup.attributes) element.attrs.set(key, value)
      for (const kid of markup.children) element.append(load(kid))
      return element
    }
    const elements = document.body.children.map(load)
    for (const element of elements) container.append(element)
    if (operation === "prepend" || sibling) {
      const position = sibling ? container.children.indexOf(target) + (operation === "after" ? 1 : 0) : 0
      if (elements.length > 0) container.children.splice(position, 0, ...container.children.splice(-elements.length))
    }
    target.html = operation === "replace" ? input : undefined
    target.text = operation !== "replace" || elements.length > 0 || input.includes("&") ? undefined : (document.text?.get(document.body) ?? []).map((piece) => piece.value).join("")
  }

  hasUserInputListeners(): boolean {
    const inputTypes = ["click", "input", "change", "keydown", "keyup", "mousedown", "mouseup", "pointerdown", "pointerup", "touchend", "submit"]
    for (const realm of this.realms.values()) {
      for (const target of [realm.window, realm.document, ...realm.document.descendants]) {
        if (inputTypes.some((type) => target.listens(type))) return true
      }
    }
    return false
  }

  idTarget(target: string): EventTargetValue | undefined {
    if (target === "window") return this.root.window
    if (target === "document") return this.root.document
    const id = target.startsWith("#") ? target.slice(1) : target
    return this.root.document.descendants.find((element) => attributeText(element, "id") === id)
  }
}
