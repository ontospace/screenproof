import { URL } from "node:url"
import type { Node } from "../../../lang/ts"
import type { CssDocument, DocumentElement } from "../../../extract/css/document"
import type { BlobStore } from "./blob"
import { ElementValue, isForm } from "./elements"
import { Events, EventTargetValue, EventValue } from "./events"
import { FormHost } from "./form-host"
import type { Forms } from "./forms"
import { Boundary, type Site } from "./model"
import type { Navigation } from "./policy"
import { Resources } from "./resources"
import { JavaScriptThrow, Native, ParsedURL, RecordValue, URLPart, VirtualElement, type Value } from "./values"
import { isCallable, type VM } from "./vm"

const eventMethods = new Set(["addEventListener", "removeEventListener", "dispatchEvent"])
const elementMethods = new Set([
  "append",
  "appendChild",
  "remove",
  "removeChild",
  "querySelector",
  "querySelectorAll",
  "setAttribute",
  "getAttribute",
  "removeAttribute",
  "hasAttribute",
  "contains",
  "click",
])
const stringAttributes = new Set(["id", "name", "type", "download", "href", "src", "loading", "action", "method", "target", "form", "rel", "srcset", "crossorigin"])
const booleanAttributes = new Map([
  ["noValidate", "novalidate"],
  ["formNoValidate", "formnovalidate"],
  ["required", "required"],
  ["disabled", "disabled"],
  ["readOnly", "readonly"],
])
const nativeControlMethods = new Set(["checkValidity", "reportValidity", "setCustomValidity"])
const localEventProperties = new Set(["onsubmit", "onload", "onerror", "onpopstate", "onclick", "onpagehide", "onpageshow", "onchange", "oninput", "onbeforeunload"])

export class DOM {
  readonly window = new EventTargetValue("Window")
  readonly document: ElementValue
  readonly body: ElementValue
  readonly events: Events
  readonly form: FormHost
  readonly resources: Resources
  private globalCounter = 0
  private readonly mounted = new Map<string, ElementValue>()
  private readonly mountedProps = new WeakMap<ElementValue, ReadonlySet<string>>()
  private readonly byMarkup = new Map<DocumentElement, ElementValue>()
  private readonly observedLinks = new Set<ElementValue>()
  private readonly checkedLinks = new Map<ElementValue, Value>()
  private readonly scheduledForms = new Set<ElementValue>()
  private readonly scheduledClicks = new Set<ElementValue>()
  private domBase: string | undefined
  private readonly nativeFormMethods = new Map<string, Native>()

  constructor(
    readonly vm: () => VM,
    readonly routes: Navigation,
    readonly blobs: BlobStore,
    forms: Forms,
    readonly defaultSite: Site,
    readonly sourceSite: (node: Node) => Site,
    readonly base: () => string
  ) {
    this.document = this.element("#document", defaultSite)
    this.body = this.element("body", defaultSite)
    this.document.append(this.body)
    this.events = new Events(vm, (target) => (target instanceof ElementValue ? [...target.ancestors, ...(target.connected ? [this.window] : [])] : []))
    this.form = new FormHost(this.document, this.events, forms, vm().schedule, sourceSite)
    this.resources = new Resources(blobs, forms, routes, this.events, vm().schedule, sourceSite, () => this.effectiveBase)
  }

  get effectiveBase(): string {
    return this.domBase ?? this.base()
  }

  get policyBase(): string | undefined {
    return this.domBase ?? (this.routes.options.base === undefined ? undefined : this.base())
  }

  element(tag: string, site: Site, node?: Node): ElementValue {
    const entry = new ElementValue(tag, ++this.globalCounter, site)
    entry.originNode = node
    return entry
  }

  private query(selector: string, root: ElementValue, node: Node): readonly ElementValue[] {
    if (!/^(?:[A-Za-z][\w-]*|\*)?(?:[.#][\w-]+)?$/.test(selector) || selector === "")
      throw new Boundary("The DOM selector needs a selector context outside tag, ID, and single-class queries.", node)
    const sections = /^([^.#]*)(?:([.#])(.*))?$/.exec(selector)!
    const tag = sections[1]?.toLowerCase()
    const kind = sections[2]
    const part = sections[3]
    return root.descendants.filter((element) => {
      if (tag && tag !== "*" && tag !== element.tag) return false
      if (kind === "#") return element.attrs.get("id") === part
      if (kind === ".")
        return String(element.attrs.get("class") ?? "")
          .split(/\s+/)
          .includes(part ?? "")
      return true
    })
  }

  private linkVisibility(element: ElementValue, node: Node): void {
    if (element.tag !== "a" || !element.connected || !element.attrs.has("href")) return
    const href = element.attrs.get("href")
    this.observedLinks.add(element)
    if (this.checkedLinks.has(element) && this.checkedLinks.get(element) === href) return
    this.checkedLinks.set(element, href)
    this.routes.observe(href, "a.href", element.attrSites.get("href") ?? element.site, node, this.policyBase)
  }

  private attributes(target: ElementValue, name: string, value: Value, node: Node): void {
    const key = name.toLowerCase()
    const site = this.sourceSite(node)
    if (name.startsWith("on")) throw new Boundary("Inline HTML handler compilation is outside this DOM projection.", node)
    if (key === "href" && (value instanceof ParsedURL || value instanceof URLPart)) {
      target.attrs.set(key, value instanceof ParsedURL ? this.routes.read(value, "href", node) : value)
    } else if (key === "href" && typeof value === "object" && value !== null) target.attrs.set(key, value)
    else target.attrs.set(key, this.routes.text(value, node))
    target.attrSites.set(key, site)
    if (key === "href" && target.tag === "a") this.linkVisibility(target, node)
    if (target.tag === "img" && ["src", "srcset", "crossorigin", "loading"].includes(key) && target.attrs.has("src")) {
      if (key !== "src") target.imageSource = undefined
      this.resources.image(target, target.attrs.get("src"), target.attrSites.get("src") ?? site, node)
    }
  }

  loadMarkup(doc: CssDocument, node: Node, siteOf: (element: DocumentElement) => Site): void {
    for (const source of doc.elements) {
      if (source.tag === "template" || source.parent?.tag === "template" || (source.parent !== undefined && !this.byMarkup.has(source.parent))) continue
      const element = source.tag === "body" ? this.body : this.element(source.tag, siteOf(source), node)
      const parent = source.parent ? this.byMarkup.get(source.parent)! : this.document
      if (!parent.append(element)) throw new Boundary("The HTML document has an invalid projected parent.", node)
      if (source.tag === "base" && this.domBase === undefined && source.attributes.has("href")) {
        const raw = source.attributes.get("href")!
        if (this.routes.options.base === undefined) {
          try {
            this.domBase = new URL(raw).href
          } catch {
            /* relative document base remains unresolved */
          }
        } else this.domBase = new URL(raw, this.base()).href
      }
      this.byMarkup.set(source, element)
      for (const [key, value] of source.attributes) {
        if (key.startsWith("on")) throw new Boundary("The document uses an inline HTML event handler.", node)
        element.attrs.set(key, value)
        element.attrSites.set(key, element.site)
      }
    }
    for (const element of this.byMarkup.values()) {
      this.linkVisibility(element, node)
      if (element.tag === "img" && element.attrs.has("src")) this.resources.image(element, element.attrs.get("src"), element.site, node)
    }
  }

  get(target: Value, key: string, node: Node): { value: Value } | undefined {
    if (!(target instanceof EventTargetValue)) return undefined
    if (eventMethods.has(key))
      return {
        value: new Native(`${target.type}.${key}`, async (args, at, self) => {
          if (self !== target) throw new JavaScriptThrow(undefined, "TypeError")
          if (key === "dispatchEvent" && isForm(target) && args[0] instanceof EventValue && args[0].event === "submit") {
            const queue = this.vm().schedule
            const attempt = this.form.forms.newAttempt()
            return await queue.within({ ...queue.context, form: target.id, attempt }, async () => await this.events.invoke(target, key, args, at))
          }
          return await this.events.invoke(target, key, args, at)
        }),
      }
    if (localEventProperties.has(key)) return { value: target.fields.get(key) ?? null }
    if (!(target instanceof ElementValue)) return undefined
    if (target.fields.has(key)) return { value: target.fields.get(key) }
    if (target === this.document) {
      if (key === "body") return { value: this.body }
      if (key === "baseURI") return { value: this.effectiveBase }
      if (key === "forms") return { value: this.document.descendants.filter(isForm) }
      if (key === "readyState") return { value: "complete" }
      if (key === "createElement" || key === "getElementById")
        return {
          value: new Native(`document.${key}`, async ([value], at, self) => {
            if (self !== target) throw new JavaScriptThrow(undefined, "TypeError")
            const text = this.routes.text(value, at)
            if (key === "getElementById") return target.descendants.find((part) => part.attrs.get("id") === text) ?? null
            return this.element(text.toLowerCase(), this.sourceSite(at), at)
          }),
        }
    }
    if (target.tag === "form") {
      const named = this.form.named(target, key)
      if (named !== undefined) return { value: named }
      if (key === "elements") return { value: [...this.form.associated(target)] }
      if (key === "submit" || key === "requestSubmit" || key === "checkValidity" || key === "reportValidity") return { value: this.formMethod(key) }
    }
    if (target.tag === "img" && key === "decode")
      return {
        value: new Native("image.decode", async (_args, _at, self) => {
          if (self !== target) throw new JavaScriptThrow(undefined, "TypeError")
          return this.resources.decode(target)
        }),
      }
    if (elementMethods.has(key) || nativeControlMethods.has(key))
      return {
        value: new Native(`${target.tag}.${key}`, async (args, at, self) => {
          if (self !== target) throw new JavaScriptThrow(undefined, "TypeError")
          return await this.elementCall(target, key, args, at)
        }),
      }
    if (key === "isConnected") return { value: target.connected }
    if (key === "tagName") return { value: target.tag.toUpperCase() }
    if (key === "localName") return { value: target.tag }
    if (key === "children") return { value: [...target.children] }
    if (key === "parentNode" || key === "parentElement") return { value: target.parent ?? null }
    if (key === "form") return { value: this.form.owner(target) ?? null }
    if (key === "value") return { value: target.attrs.get("value") ?? "" }
    if (key === "checked") return { value: target.attrs.has("checked") }
    if (booleanAttributes.has(key)) return { value: target.attrs.has(booleanAttributes.get(key)!) }
    if (key === "href" || key === "src") {
      const input = target.attrs.get(key)
      if (input === undefined) return { value: "" }
      const url = this.routes.parse(input, this.effectiveBase, node)
      return { value: url === undefined ? input : this.routes.read(url, "href", node) }
    }
    if (stringAttributes.has(key)) return { value: target.attrs.get(key) ?? "" }
    return undefined
  }

  formMethod(key: string): Native {
    const found = this.nativeFormMethods.get(key)
    if (found !== undefined) return found
    const method = new Native(`HTMLFormElement.prototype.${key}`, async ([value], at, self) => {
      if (!isForm(self)) throw new JavaScriptThrow(undefined, "TypeError")
      if (key === "submit") await this.form.submit(self, undefined, true, at)
      else if (key === "requestSubmit") await this.form.request(self, value, at)
      else return await this.form.valid(self, at)
      return undefined
    })
    this.nativeFormMethods.set(key, method)
    return method
  }

  set(target: Value, key: string, value: Value, node: Node): boolean {
    if (!(target instanceof EventTargetValue)) return false
    if (localEventProperties.has(key)) {
      target.fields.set(key, value)
      this.events.set(target, key.slice(2), value)
      return true
    }
    if (!(target instanceof ElementValue)) return false
    if (booleanAttributes.has(key)) {
      const attribute = booleanAttributes.get(key)!
      if (value) target.attrs.set(attribute, "")
      else target.attrs.delete(attribute)
    } else if (key === "value") target.fields.set(key, this.routes.text(value, node))
    else if (key === "checked") target.fields.set(key, Boolean(value))
    else if (stringAttributes.has(key)) this.attributes(target, key, value, node)
    else if (key === "textContent" && target.children.length === 0) target.fields.set(key, this.routes.text(value, node))
    else if (key === "innerHTML" || key === "outerHTML" || key === "textContent") throw new Boundary("Markup mutation needs a new DOM parse and mutation projection.", node)
    else target.fields.set(key, value)
    return true
  }

  private async elementCall(target: ElementValue, key: string, args: readonly Value[], node: Node): Promise<Value> {
    const arg = args[0]
    switch (key) {
      case "append":
      case "appendChild":
        for (const child of key === "append" ? args : [arg]) {
          if (!(child instanceof ElementValue)) {
            if (key === "append" && typeof child === "string") continue
            throw new JavaScriptThrow(undefined, "TypeError")
          }
          if (!target.append(child)) throw new JavaScriptThrow(undefined, "HierarchyRequestError")
          for (const element of [child, ...child.descendants]) this.linkVisibility(element, node)
        }
        return key === "appendChild" ? arg : undefined
      case "remove":
        target.detach()
        return undefined
      case "removeChild":
        if (!(arg instanceof ElementValue) || arg.parent !== target) throw new JavaScriptThrow(undefined, "NotFoundError")
        arg.detach()
        return arg
      case "contains":
        return arg === target || (arg instanceof ElementValue && arg.ancestors.includes(target))
      case "querySelector":
        return this.query(this.routes.text(arg, node), target, node)[0] ?? null
      case "querySelectorAll":
        return [...this.query(this.routes.text(arg, node), target, node)]
      case "getAttribute":
        return target.attrs.get(this.routes.text(arg, node).toLowerCase()) ?? null
      case "hasAttribute":
        return target.attrs.has(this.routes.text(arg, node).toLowerCase())
      case "setAttribute":
        this.attributes(target, this.routes.text(arg, node), args[1], node)
        return undefined
      case "removeAttribute": {
        const name = this.routes.text(arg, node).toLowerCase()
        target.attrs.delete(name)
        if (name === "href") this.checkedLinks.delete(target)
        if (name === "src" && target.tag === "img") this.resources.image(target, "", this.sourceSite(node), node)
        return undefined
      }
      case "setCustomValidity":
        target.fields.set("customValidity", this.routes.text(arg, node))
        return undefined
      case "click":
        await this.click(target, node)
        return undefined
      default:
        throw new Boundary(`DOM method '${key}' is outside this lowering.`, node)
    }
  }

  async click(target: ElementValue, node: Node): Promise<void> {
    const queue = this.vm().schedule
    if (target.clicking || this.form.disabled(target)) return
    target.clicking = true
    try {
      const event = new EventValue("click", true, true)
      if (!(await this.events.dispatch(target, event, node))) return
      if (target.tag === "a" && target.attrs.has("href")) {
        const input = target.attrs.get("href")
        const site = target.attrSites.get("href") ?? target.site
        if (!this.observedLinks.has(target)) this.routes.observe(input, "a.click", site, node, this.policyBase)
        const url = this.routes.parse(input, this.effectiveBase, node)?.url
        if (url !== undefined && this.blobs.tracks(url.href)) {
          if (target.attrs.has("download")) this.blobs.acquire(url.href, "anchor download request", this.sourceSite(node), queue.now)
          else if (this.blobs.revoked(url.href)) this.blobs.acquire(url.href, "anchor activation after revocation", this.sourceSite(node), queue.now)
          else this.blobs.uncertain(url.href, this.sourceSite(node), "The top-level Blob navigation's acquisition point depends on navigation processing.")
        }
      }
      if (this.form.submitter(target)) {
        const form = this.form.owner(target)
        if (form !== undefined) await this.form.submit(form, target, false, node, target.site)
      }
    } finally {
      target.clicking = false
    }
  }

  async mount(value: Value, root = "root"): Promise<void> {
    const rendered = new Set<string>()
    await this.reconcile(value, this.body, root, rendered)
    for (const [key, element] of this.mounted) {
      if (!(key.startsWith(root + ".") || key.startsWith(root + ":")) || rendered.has(key)) continue
      element.detach()
      this.mounted.delete(key)
    }
  }

  private async reconcile(value: Value, parent: ElementValue, key: string, rendered: Set<string>): Promise<void> {
    if (Array.isArray(value)) {
      for (const [index, item] of value.entries()) await this.reconcile(item, parent, `${key}.${index}`, rendered)
      return
    }
    if (!(value instanceof VirtualElement)) return
    const site = this.sourceSite(value.node)
    const anchor = `${key}:${site.file}:${site.offset}:${String(value.props.get("key") ?? "")}`
    rendered.add(anchor)
    let element = this.mounted.get(anchor)
    if (element === undefined || element.tag !== value.tag) {
      element?.detach()
      element = this.element(value.tag, site, value.node)
      this.mounted.set(anchor, element)
      parent.append(element)
    }
    const previous = this.mountedProps.get(element) ?? new Set<string>()
    for (const prop of previous) {
      if (value.props.has(prop)) continue
      if (prop.startsWith("on")) this.events.set(element, prop.slice(2).toLowerCase(), undefined, true)
      if (booleanAttributes.has(prop)) element.attrs.delete(booleanAttributes.get(prop)!)
      else if (stringAttributes.has(prop)) element.attrs.delete(prop)
    }
    this.mountedProps.set(element, new Set(value.props.keys()))
    for (const [prop, input] of value.props) {
      if (prop === "dangerouslySetInnerHTML") throw new Boundary("Injected JSX markup needs an HTML parse and mount projection.", value.node)
      if (prop === "ref") {
        if (input instanceof RecordValue) input.fields.set("current", element)
        else if (isCallable(input)) await this.vm().invoke(input, [element], value.node)
        else if (input != null) throw new Boundary("The JSX ref needs a modeled object or callback.", value.node)
      } else if (prop.startsWith("on")) this.events.set(element, prop.slice(2).toLowerCase(), input, true)
      else if (prop === "className") this.attributes(element, "class", input, value.node)
      else if (prop === "value" || prop === "checked" || booleanAttributes.has(prop)) this.set(element, prop, input, value.node)
      else if (stringAttributes.has(prop) || prop === "form") {
        if (input == null) element.attrs.delete(prop)
        else this.attributes(element, prop, input, value.node)
      }
    }
    await this.reconcile([...value.children], element, anchor, rendered)
  }

  userTasks(node: Node, formsEnabled: boolean, clicksEnabled: boolean): void {
    const queue = this.vm().schedule
    for (const element of this.document.descendants) {
      if (formsEnabled && isForm(element) && !this.scheduledForms.has(element) && [element, ...element.ancestors, this.window].some((target) => target.listens("submit"))) {
        this.scheduledForms.add(element)
        const fire = async (): Promise<void> => {
          if (!element.connected) return
          const buttons = this.form.associated(element).filter((target) => this.form.submitter(target))
          const button = buttons.find((target) => !this.form.disabled(target))
          if (button !== undefined) await this.click(button, node)
          else if (buttons.length === 0) await this.form.submit(element, undefined, false, node, element.site)
        }
        queue.task(
          "user",
          0,
          "first submit intent",
          async () => {
            await fire()
            queue.task("user", 0, "second submit intent", fire, {})
          },
          {}
        )
      }
      if (clicksEnabled && element.tag !== "form" && !this.form.submitter(element) && !this.scheduledClicks.has(element) && element.listens("click")) {
        this.scheduledClicks.add(element)
        queue.task(
          "user",
          0,
          "click on registered target",
          async () => {
            if (element.connected) await this.click(element, element.originNode ?? node)
          },
          {}
        )
      }
    }
  }
}
