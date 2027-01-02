import { webError } from "./model"
import type { Node } from "../../../lang/ts"
import { EventTargetValue, EventValue } from "../nav/events"
import { Boundary } from "../nav/model"
import { JavaScriptThrow, Native, asPrimitive, type Value } from "../nav/values"
import { CookieJar, observeCookie } from "./cookies"
import { Element, PolicyTree, attributeText, isSimpleTag, markupValue, readyEvents, type Realm } from "./dom-tree"
import { capabilityCheck } from "./sandbox"
import { TrustedValue } from "./trusted"

const identifierCharacters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-"
const trustedElementMethods = new Set(["insertAdjacentHTML", "setHTMLUnsafe"])

const inputMethods = new Set(["showPicker", "submit", "requestSubmit", "createElement", "getElementById", "write", "writeln"])

export class PolicyDom extends PolicyTree {
  private readonly methodValues = new Map<string, Native>()
  private rootCookies: CookieJar | undefined

  private cookies(owner: Realm, node: Node): CookieJar {
    if (owner !== this.root) throw new Boundary("Nested cookie access needs the frame's effective cookie URL and shared jar.", node)
    const profile = this.options.cookie
    this.rootCookies ??= new CookieJar(profile === undefined || owner.origin !== "null" ? profile : { ...profile, opaqueOrigin: true }, owner.url)
    return this.rootCookies
  }
  private query(element: Element, key: string, value: Value, node: Node): Value {
    const selector = String(asPrimitive(value, node))
    const name = selector.startsWith("#") ? selector.slice(1) : selector
    if (name === "" || [...name].some((char) => !identifierCharacters.includes(char)))
      throw new Boundary("The selector requires a DOM selector model beyond simple IDs and tags.", node)
    const byId = key === "getElementById" || selector.startsWith("#")
    const matches = element.descendants.filter((child) => (byId ? attributeText(child, "id") === name : child.tag === name.toLowerCase()))
    return key === "querySelectorAll" ? matches : (matches[0] ?? null)
  }

  private eventName(key: string): string | undefined {
    const event = key.startsWith("on") ? key.slice(2) : ""
    return readyEvents.has(event) ? event : undefined
  }

  eventTarget(target: EventTargetValue, key: string): EventTargetValue {
    if (target instanceof Element && target.tag === "body" && ["onunload", "onbeforeunload", "onpageshow", "onpagehide", "onload"].includes(key)) return target.owner.window
    return target
  }

  read(target: Value, key: string, node: Node): { value: Value } | undefined {
    if (!(target instanceof Element)) return undefined
    const owner = target.owner
    if (key === "ownerDocument") return { value: target === owner.document ? null : owner.document }
    if (key === "isConnected") return { value: target.connected }
    if (key === "parentElement") return { value: target.parent instanceof Element && target.parent.tag !== "#document" ? target.parent : null }
    if (key === "children") return { value: target.children.slice() }
    if (key === "tagName") return { value: target.tag.toUpperCase() }
    if (key === "textContent" || key === "innerText" || (target.tag === "script" && key === "text")) {
      if (target.text === undefined) throw new Boundary("The text read needs its rendered or parsed DOM content.", node)
      return { value: target.text }
    }
    if (key === "innerHTML") {
      if (target.html === undefined) throw new Boundary("HTML serialization after this mutation is not modeled.", node)
      return { value: target.html }
    }
    if (key === "id" || key === "src" || key === "srcdoc" || key === "target" || key === "href") return { value: target.attrs.get(key) ?? "" }
    if (key === "disabled" || key === "readOnly") return { value: target.attrs.has(key.toLowerCase()) }
    if (key === "type" && target.tag === "input") return { value: target.attrs.get("type") ?? "text" }
    if (target.tag === "iframe" && key === "contentWindow") return { value: target.frame?.window ?? null }
    if (target.tag === "iframe" && key === "contentDocument") {
      if (!target.frame) return { value: null }
      try {
        this.realmAccess(target.frame, node)
        return { value: target.frame.document }
      } catch (error) {
        if (!(error instanceof JavaScriptThrow)) throw error
        return { value: null }
      }
    }
    if (target.tag === "#document") {
      if (key === "body") return { value: owner.body }
      if (key === "head") return { value: owner.head }
      if (key === "documentElement") return { value: owner.html }
      if (key === "defaultView") return { value: owner.window }
      if (key === "URL") return { value: owner.url?.href }
      if (key === "readyState") return { value: "complete" }
      if (key === "visibilityState") return { value: "visible" }
      if (key === "cookie") return { value: this.cookies(owner, node).read(node) }
    }
    if (this.method(target, key) === undefined) return undefined
    const brand = inputMethods.has(key) ? target.tag : target.tag === "#document" ? "Document" : "Element"
    const descriptor = `${target.owner.window === this.root.window ? "root" : target.owner.document.id}:${brand}.${key}`
    const existing = this.methodValues.get(descriptor)
    if (existing !== undefined) return { value: existing }
    const method = new Native(`${brand}.${key}`, async (args, at, self) => {
      if (!(self instanceof Element) || (inputMethods.has(key) && self.tag !== brand)) throw webError("TypeError")
      const implementation = this.method(self, key)
      if (implementation === undefined) throw webError("TypeError")
      return await implementation(args, at)
    })
    this.methodValues.set(descriptor, method)
    return { value: method }
  }

  async write(target: Value, key: string, value: Value, node: Node): Promise<boolean> {
    if (!(target instanceof Element)) return false
    const event = this.eventName(key)
    if (event !== undefined) {
      this.events(this.eventTarget(target, key), event, value, node)
      return true
    }
    if (key === "cookie" && target.tag === "#document") {
      const cookie = this.options.cookie
      const context = cookie === undefined || target.owner.origin !== "null" ? cookie : { ...cookie, opaqueOrigin: true }
      if (target.owner !== this.root) throw new Boundary("A nested cookie setter needs the frame's effective cookie URL and context.", node)
      this.cookies(target.owner, node).write(observeCookie(this.sink, context, value, node, "document.cookie", target.owner.url))
      return true
    }
    if (key === "innerHTML" || key === "outerHTML") {
      const script = target.tag === "script" && key === "innerHTML"
      const html = await target.owner.trusted.apply(value, script ? "Script" : "Html", `Element ${key}`, node)
      if (script) target.text = html
      else if (key === "innerHTML") this.fragment(target, html, node, "replace")
      else if (target.parent instanceof Element) {
        if (target.parent.tag === "#document") throw webError("NoModificationAllowedError")
        this.fragment(target, html, node, "before")
        target.detach()
      }
      return true
    }
    if (key === "textContent" || key === "innerText" || (target.tag === "script" && key === "text")) {
      target.text = target.tag === "script" ? await target.owner.trusted.apply(value, "Script", `HTMLScriptElement ${key}`, node) : markupValue(value, node)
      target.html = undefined
      for (const child of target.children.slice()) child.detach()
      return true
    }
    if (["src", "srcdoc", "id", "target", "href", "type", "name", "value", "method", "action"].includes(key) || (key === "sandbox" && target.tag === "iframe")) {
      await this.attribute(target, key, value, node)
      return true
    }
    if (key === "disabled" || key === "readOnly") {
      if (value) target.attrs.set(key.toLowerCase(), "")
      else target.attrs.delete(key.toLowerCase())
      return true
    }
    return false
  }

  private method(target: Element, key: string): ((args: readonly Value[], node: Node) => Promise<Value>) | undefined {
    if (key === "querySelector" || key === "querySelectorAll" || (key === "getElementById" && target.tag === "#document"))
      return async ([value], node) => this.query(target, key, value, node)
    if (key === "createElement" && target.tag === "#document")
      return async ([name, options], node) => {
        if (options !== undefined) throw new Boundary("Customized built-in elements need lifecycle lowering.", node)
        const tag = String(asPrimitive(name, node)).toLowerCase()
        if (!isSimpleTag(tag) || tag.includes("-")) throw new Boundary("The tag's creation needs additional HTML element semantics.", node)
        return this.element(tag, target.owner, node)
      }
    if (key === "append" || key === "appendChild")
      return async (values, node) => {
        for (const value of key === "appendChild" ? values.slice(0, 1) : values) {
          if (!(value instanceof Element)) {
            if (key === "appendChild") throw webError("TypeError")
            if (target.text !== undefined) target.text += markupValue(value, node)
            continue
          }
          if (value.owner !== target.owner) throw new Boundary("DOM adoption between documents needs an owner-document transition.", node)
          const moved = value.connected
          if (!target.append(value)) throw webError("HierarchyRequestError")
          target.html = undefined
          if (!moved) this.afterConnect(value, node)
          else if (value.tag === "iframe") throw new Boundary("Reinserting an active frame needs document replacement semantics.", node)
        }
        return key === "appendChild" ? values[0] : undefined
      }
    if (key === "remove")
      return async (_args, node) => {
        if (target.tag === "iframe") throw new Boundary("Removing a live frame needs browsing context teardown.", node)
        target.detach()
        return undefined
      }
    if (key === "setAttribute" || key === "removeAttribute" || key === "hasAttribute" || key === "getAttribute")
      return async ([name, value], node) => {
        const attr = String(asPrimitive(name, node)).toLowerCase()
        if (key === "getAttribute") return target.attrs.get(attr) ?? null
        if (key === "hasAttribute") return target.attrs.has(attr)
        if (key === "removeAttribute") {
          target.attrs.delete(attr)
          if (target.tag === "iframe" && target.connected && (attr === "src" || attr === "srcdoc")) this.prepareFrame(target, node)
        } else await this.attribute(target, attr, value, node)
        return undefined
      }
    if (trustedElementMethods.has(key))
      return async ([value, html], node) => {
        if (key === "setHTMLUnsafe") throw new Boundary("setHTMLUnsafe needs explicit TrustedHTML parser options and sanitizer semantics.", node)
        const position = String(asPrimitive(value, node)).toLowerCase()
        const operation =
          position === "beforeend" ? "append" : position === "afterbegin" ? "prepend" : position === "beforebegin" ? "before" : position === "afterend" ? "after" : undefined
        if (!operation) throw webError("SyntaxError")
        this.fragment(target, await target.owner.trusted.apply(html, "Html", "Element insertAdjacentHTML", node), node, operation)
        return undefined
      }
    if ((key === "write" || key === "writeln") && target.tag === "#document")
      return async (args, node) => {
        const allTrusted = args.length > 0 && args.every((value) => value instanceof TrustedValue && value.kind === "Html")
        const text = args.map((value) => markupValue(value, node)).join("") + (key === "writeln" ? "\n" : "")
        const html = await target.owner.trusted.apply(allTrusted ? new TrustedValue("Html", text, "all arguments") : text, "Html", `Document ${key}`, node)
        target.owner.window.listeners.clear()
        target.listeners.clear()
        this.fragment(target.owner.body, html, node, "replace", true)
        return undefined
      }
    if (key === "click")
      return async (_args, node) => {
        if (target.attrs.has("disabled")) return undefined
        const event = new EventValue("click", true, true)
        event.fields.set("isTrusted", false)
        const ran = await this.dispatch(target, event, node)
        if (ran && target.tag === "a" && target.attrs.has("href")) this.navigation(target.owner, attributeText(target, "href")!, node)
        if (ran && (target.tag === "button" || target.tag === "input") && target.ancestors.some((ancestor) => ancestor.tag === "form"))
          throw new Boundary("Implicit click submission needs the associated form's submitter and validation state.", node)
        return undefined
      }
    if ((key === "submit" || key === "requestSubmit") && target.tag === "form")
      return async (_args, node) => {
        if (!target.connected) return undefined
        if (!capabilityCheck(this.sink, target.owner.layers, "Forms", "form submission", node)) return undefined
        if (key === "requestSubmit") {
          const ran = await this.dispatch(target, new EventValue("submit", true, true), node)
          if (!ran) return undefined
        }
        if (target.attrs.has("action")) this.navigation(target.owner, attributeText(target, "action")!, node)
        return undefined
      }
    if (key === "requestFullscreen" || (key === "showPicker" && (target.tag === "input" || target.tag === "select")))
      return async (_args, node) => this.activationApi(target, key, node)
    return undefined
  }
}

export const isElement = (input: Value): input is Element => input instanceof Element
