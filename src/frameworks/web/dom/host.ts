import type { Node } from "../../../lang/ts"
import type { CssSite } from "../../../extract/css/syntax"
import { type FocusRequest } from "./focus"
import { DomOverlay } from "./overlay"
import { DomNode, Unsupported, inclusiveParents } from "./model"
import { DomEvent, Collection, JsError, Native, RecordValue, UnknownValue, expectNode, expectPrimitive, expectString, type Context, type Value } from "./values"
import { computedStyle, serializedInlineProperty, setInlineProperty, replaceMarkup } from "./host-style"
import type { DomTree } from "./tree"
import type { DomStyles } from "./styles"
import type { DomEvents } from "./events"
import type { Schedule } from "./schedule"
import type { LiveScan } from "./live"

const methods = new Set([
  "querySelector",
  "querySelectorAll",
  "getElementById",
  "getElementsByTagName",
  "getElementsByClassName",
  "createElement",
  "append",
  "appendChild",
  "prepend",
  "insertBefore",
  "removeChild",
  "remove",
  "replaceChildren",
  "replaceWith",
  "before",
  "after",
  "contains",
  "isSameNode",
  "getRootNode",
  "matches",
  "closest",
  "getAttribute",
  "hasAttribute",
  "setAttribute",
  "removeAttribute",
  "toggleAttribute",
  "attachShadow",
  "addEventListener",
  "removeEventListener",
  "dispatchEvent",
  "click",
  "show",
  "showModal",
  "close",
  "showPopover",
  "hidePopover",
  "togglePopover",
  "focus",
  "blur",
])
const reflected = new Map([
  ["id", "id"],
  ["className", "class"],
  ["tabIndex", "tabindex"],
  ["role", "role"],
  ["popover", "popover"],
  ["title", "title"],
  ["name", "name"],
  ["type", "type"],
  ["href", "href"],
])
const boolAttributes = new Set(["inert", "hidden", "disabled", "open", "autofocus"])
const cssName = (key: string): string => (key.startsWith("--") ? key : key.replace(/[A-Z]/g, (letter) => "-" + letter.toLowerCase()))
const classTokens = (raw: string): string[] => raw.split(/[\t\n\f\r ]+/).filter(Boolean)
const numericIndex = (key: string): number | undefined => {
  const index = Number(key)
  return Number.isSafeInteger(index) && index >= 0 && String(index) === key ? index : undefined
}

export class HostDom {
  readonly overlay: DomOverlay
  get focusRequests(): readonly FocusRequest[] {
    return this.overlay.requests
  }
  private readonly collections = new WeakMap<DomNode, Map<string, Collection>>()
  private readonly attrListeners = new WeakMap<DomNode, Map<string, Value>>()
  constructor(
    readonly tree: DomTree,
    readonly styles: DomStyles,
    readonly schedule: Schedule,
    readonly events: DomEvents,
    readonly live: LiveScan,
    readonly context: Context
  ) {
    this.overlay = new DomOverlay(tree, styles, schedule, events)
  }

  collection(node: DomNode, kind = "children", value = ""): Collection {
    const cache = this.collections.get(node) ?? new Map<string, Collection>()
    this.collections.set(node, cache)
    const key = kind + ":" + value
    const collection = cache.get(key)
    if (collection !== undefined) return collection
    const resolve = (): readonly DomNode[] => {
      if (kind === "children") return node.children
      const all = this.tree.descendants(node)
      return kind === "tag"
        ? all.filter((element) => element.tag === value || value === "*")
        : classTokens(value).length === 0
          ? []
          : all.filter((element) => classTokens(value).every((token) => classTokens(element.attrs.get("class") ?? "").includes(token)))
    }
    const created = new Collection(node, resolve, true, kind)
    cache.set(key, created)
    return created
  }

  get(receiver: Value, key: string, node: Node): { value: Value } | undefined {
    const site = this.context.site(node)
    if (receiver instanceof DomNode) {
      if (key === "children") return { value: this.collection(receiver) }
      if (key === "childElementCount") return { value: receiver.children.length }
      if (key === "firstElementChild") return { value: receiver.children[0] ?? null }
      if (key === "lastElementChild") return { value: receiver.children.at(-1) ?? null }
      if (key === "parentElement") return { value: receiver.parent?.kind === "element" ? receiver.parent : null }
      if (key === "parentNode") return { value: receiver.parent ?? null }
      if (key === "ownerDocument") return { value: receiver.kind === "document" ? null : this.tree.document }
      if (key === "documentElement" && receiver.kind === "document") return { value: this.tree.html }
      if (key === "head" && receiver.kind === "document") return { value: this.tree.head }
      if (key === "body" && receiver.kind === "document") return { value: this.tree.body }
      if (key === "readyState" && receiver.kind === "document") return { value: "interactive" }
      if (key === "activeElement" && (receiver.kind === "document" || receiver.kind === "shadow")) return { value: this.overlay.activeElement(receiver) }
      if (key === "shadowRoot") return { value: receiver.shadow?.shadowMode === "open" ? receiver.shadow : null }
      if (key === "host" && receiver.kind === "shadow") return { value: receiver.host }
      if (key === "mode" && receiver.kind === "shadow") return { value: receiver.shadowMode }
      if (key === "isConnected") return { value: this.tree.connected(receiver) }
      if (key === "localName" && receiver.kind === "element") return { value: receiver.tag }
      if (key === "tagName" && receiver.kind === "element") return { value: receiver.tag.toUpperCase() }
      if (key === "nodeType") return { value: receiver.kind === "element" ? 1 : receiver.kind === "document" ? 9 : 11 }
      if (key === "previousElementSibling" || key === "nextElementSibling") {
        const list = receiver.parent?.children ?? []
        return { value: list[list.indexOf(receiver) + (key === "previousElementSibling" ? -1 : 1)] ?? null }
      }
      if (boolAttributes.has(key)) return { value: receiver.attrs.has(key) }
      const attr = reflected.get(key)
      if (attr !== undefined) {
        const raw = receiver.attrs.get(attr)
        if (key === "tabIndex") return { value: raw !== undefined ? Number.parseInt(raw, 10) : ["button", "input", "select", "textarea"].includes(receiver.tag) ? 0 : -1 }
        if (key === "popover") return { value: raw === undefined ? null : raw === "manual" || raw === "hint" ? raw : "auto" }
        if (key === "href") return { value: new UnknownValue("The URL base is outside the DOM projection.") }
        return { value: raw ?? "" }
      }
      if (key === "classList" || key === "style" || key === "dataset") return { value: new Native("view:" + key, receiver) }
      if (key === "offsetWidth" || key === "offsetHeight" || key === "clientWidth" || key === "clientHeight") {
        this.schedule.flush()
        return { value: new UnknownValue("The style flush is modeled, but the numeric geometry is not.") }
      }
      if (methods.has(key)) return { value: new Native("node:" + key, receiver) }
      if (receiver.properties.has(key)) return { value: receiver.properties.get(key) as Value }
      if (key.startsWith("on")) return { value: this.attrListeners.get(receiver)?.get(key) ?? null }
      return undefined
    }
    if (receiver instanceof Collection) {
      if (key === "length") return { value: this.live.collectionLength(receiver, node) }
      const index = numericIndex(key)
      if (index !== undefined) return { value: this.live.index(receiver, index) }
      if (key === "item" || key === "namedItem" || (key === "forEach" && !receiver.live)) return { value: new Native("collection:" + key, receiver) }
      const matched = receiver.values().find((item) => item.attrs.get("id") === key || item.attrs.get("name") === key)
      return { value: matched }
    }
    if (receiver instanceof DomEvent) {
      switch (key) {
        case "target":
        case "srcElement":
          return { value: receiver.target }
        case "currentTarget":
          return { value: receiver.receiver ?? null }
        case "type":
          return { value: receiver.type }
        case "bubbles":
          return { value: receiver.bubbles }
        case "composed":
          return { value: receiver.composed }
        case "cancelable":
          return { value: receiver.cancelable }
        case "eventPhase":
          return { value: receiver.phase }
        case "defaultPrevented":
          return { value: receiver.defaultPrevented }
        case "composedPath":
          return { value: new Native("event:path", receiver) }
        case "preventDefault":
          return { value: new Native("event:prevent", receiver) }
        case "stopPropagation":
          return { value: new Native("event:stop", receiver) }
        case "stopImmediatePropagation":
          return { value: new Native("event:immediate", receiver) }
        default:
          return { value: receiver.fields.get(key) }
      }
    }
    if (receiver instanceof Native && receiver.op.startsWith("view:")) {
      const target = expectNode(receiver.owner, site)
      if (receiver.op === "view:classList") {
        if (key === "value") return { value: target.attrs.get("class") ?? "" }
        if (["add", "remove", "toggle", "replace", "contains"].includes(key)) return { value: new Native("classList:" + key, target) }
      } else if (receiver.op === "view:dataset") {
        return { value: target.attrs.get("data-" + cssName(key)) }
      } else {
        if (["setProperty", "getPropertyValue", "removeProperty"].includes(key)) return { value: new Native(receiver.op.slice(5) + ":" + key, target) }
        if (key === "cssText" && receiver.op === "view:style") return { value: target.attrs.get("style") ?? "" }
        return { value: this.cssGet(target, cssName(key), receiver.op === "view:computed") }
      }
    }
    return undefined
  }

  write(receiver: Value, key: string, value: Value, site: CssSite): boolean {
    if (receiver instanceof DomNode) {
      if (boolAttributes.has(key)) {
        this.tree.attr(receiver, key, value ? "" : undefined)
        return true
      }
      const attr = reflected.get(key)
      if (attr !== undefined) {
        this.tree.attr(receiver, attr, expectString(value, site))
        return true
      }
      if (key === "innerHTML") {
        replaceMarkup(this.tree, receiver, expectString(value, site), site)
        return true
      }
      if (key === "textContent" || key === "innerText") {
        for (const old of [...receiver.children]) this.tree.detach(old)
        receiver.properties.set(key, value == null ? "" : expectString(value, site))
        this.tree.dumpEffect(`set ${receiver.id} ${key} to ${String(receiver.properties.get(key))}`)
        return true
      }
      if (key.startsWith("on")) {
        const callbacks = this.attrListeners.get(receiver) ?? new Map<string, Value>()
        this.attrListeners.set(receiver, callbacks)
        const type = key.slice(2)
        if (callbacks.has(key)) this.events.remove(receiver, type, callbacks.get(key), false)
        callbacks.set(key, value)
        this.events.add(receiver, type, value, false, site)
        this.schedule.listener(type, value)
        return true
      }
      throw new Unsupported(site, `Write to DOM property '${key}' may have unmodeled host effects.`)
    }
    if (receiver instanceof Native && receiver.op.startsWith("view:")) {
      const target = expectNode(receiver.owner, site)
      if (receiver.op === "view:style") {
        if (key === "cssText") this.tree.attr(target, "style", expectString(value, site))
        else setInlineProperty(this.tree, target, cssName(key), value == null ? "" : expectString(value, site))
      } else if (receiver.op === "view:classList" && key === "value") this.tree.attr(target, "class", expectString(value, site))
      else if (receiver.op === "view:dataset") this.tree.attr(target, "data-" + cssName(key), expectString(value, site))
      else throw new Unsupported(site, `Unknown DOM view property '${key}'.`)
      return true
    }
    return false
  }

  async call(native: Native, args: readonly Value[], site: CssSite, receiver: Value): Promise<{ value: Value } | undefined> {
    const [category, op] = native.op.split(":")
    if (category === "node") {
      if (!(receiver instanceof DomNode)) throw new JsError("TypeError: an unbound DOM method has no compatible receiver.")
      return { value: await this.nodeCall(receiver, op!, args, site) }
    }
    if (category === "collection" && native.owner instanceof Collection) {
      if (!(receiver instanceof Collection)) throw new JsError("TypeError: an unbound collection method has no compatible receiver.")
      const collection = receiver
      if (op === "item") return { value: this.live.index(collection, Number(expectPrimitive(args[0], site))) ?? null }
      if (op === "namedItem") {
        const key = expectString(args[0], site)
        return { value: key.length === 0 ? null : (collection.values().find((item) => item.attrs.get("id") === key || item.attrs.get("name") === key) ?? null) }
      }
      if (op === "forEach") {
        for (const [i, item] of collection.values().entries()) await this.context.invoke(args[0], [item, i, collection], site)
        return { value: undefined }
      }
    }
    if (category === "event" && native.owner instanceof DomEvent) {
      if (!(receiver instanceof DomEvent)) throw new JsError("TypeError: an unbound event method has no compatible receiver.")
      const event = receiver
      if (op === "path") return { value: [...this.events.readPath(event)] }
      if (op === "prevent" && event.cancelable) event.defaultPrevented = true
      if (op === "stop" || op === "immediate") event.stopped = true
      if (op === "immediate") event.immediate = true
      return { value: undefined }
    }
    if (category === "classList") return { value: this.classCall(expectNode(native.owner, site), op!, args, site) }
    if (category === "style" || category === "computed") {
      const target = expectNode(native.owner, site)
      const name = expectString(args[0], site)
      if (op === "getPropertyValue") return { value: this.cssGet(target, name, category === "computed") }
      if (category === "computed") throw new JsError("NoModificationAllowedError: computed style is read-only.")
      const previous = this.cssGet(target, name, false)
      if (op === "removeProperty") {
        setInlineProperty(this.tree, target, name, "")
        return { value: previous }
      }
      const priority = args[2] === undefined ? "" : expectString(args[2], site).toLowerCase()
      if (priority !== "" && priority !== "important") return { value: undefined }
      setInlineProperty(this.tree, target, name, expectString(args[1], site), priority === "important")
      return { value: undefined }
    }
    return undefined
  }

  private async nodeCall(target: DomNode, op: string, args: readonly Value[], site: CssSite): Promise<Value> {
    const string = (index = 0) => expectString(args[index], site)
    const element = (index = 0) => expectNode(args[index], site)
    if (op === "createElement" && target.kind === "document") {
      const tag = string().toLowerCase()
      if (!/^[a-z][a-z0-9-]*$/.test(tag) || args[1] !== undefined) throw new Unsupported(site, "Custom element construction or a namespaced tag needs a custom DOM model.")
      return this.tree.make(tag, site)
    }
    if (op === "getElementById") {
      const id = string()
      const match = this.tree.descendants(target).find((item) => item.attrs.get("id") === id) ?? null
      if (match === null && !this.tree.input.html && !this.tree.input.path.endsWith("tsx") && !this.tree.input.path.endsWith("jsx")) {
        throw new Unsupported(site, `No closed document defines '${id}' outside the modeled script.`)
      }
      return match
    }
    if (op === "querySelector" || op === "querySelectorAll" || op === "closest" || op === "matches") {
      if (op === "closest") {
        const path = this.events.referencePath(target)
        if (path !== undefined) {
          const nearest = path.find((item) => item.kind === "element" && this.tree.select(item, string(), "matches", site).length > 0)
          if (nearest !== undefined) this.events.boundary("closest", nearest, target, true)
          return nearest ?? null
        }
      }
      const matched = this.tree.select(target, string(), op === "querySelector" ? "first" : op === "querySelectorAll" ? "all" : op, site)
      if (op === "matches") return matched.length > 0
      if (op === "querySelectorAll") return new Collection(target, () => matched, false, "NodeList snapshot")
      if (op === "querySelector" && target.kind === "document" && matched.length === 0 && this.tree.input.html === undefined)
        throw new Unsupported(site, `The standalone entry does not establish a DOM match for '${string()}'.`)
      if (op === "closest" && matched[0] !== undefined) this.events.boundary("closest", matched[0], target, true)
      return matched[0] ?? null
    }
    if (op === "getElementsByTagName" || op === "getElementsByClassName")
      return this.collection(target, op === "getElementsByTagName" ? "tag" : "class", op === "getElementsByTagName" ? string().toLowerCase() : string())
    if (op === "contains") {
      const inside = args[0] == null ? false : (this.events.referencePath(args[0]) ?? inclusiveParents(element())).includes(target)
      this.events.boundary("contains", target, args[0], inside)
      return inside
    }
    if (op === "isSameNode") {
      const inside = args[0] === target || this.events.referenceEquality(args[0], target)
      this.events.boundary("isSameNode", target, args[0], inside)
      return inside
    }
    if (op === "getRootNode") {
      const base = inclusiveParents(target).at(-1)!
      if (!(args[0] instanceof RecordValue) || args[0].fields.get("composed") !== true || base.kind !== "shadow") return base
      for (let item: DomNode = base; ;) {
        if (item.kind !== "shadow" || item.host === undefined) return item
        item = inclusiveParents(item.host).at(-1)!
      }
    }
    if (op === "attachShadow") {
      const mode = args[0] instanceof RecordValue ? args[0].fields.get("mode") : undefined
      if (mode !== "open" && mode !== "closed") throw new Unsupported(site, "Shadow root mode is unresolved.")
      return this.tree.attach(target, mode, site)
    }
    if (op === "getAttribute" || op === "hasAttribute" || op === "setAttribute" || op === "toggleAttribute" || op === "removeAttribute") {
      const attribute = string().toLowerCase()
      if (op === "getAttribute") return target.attrs.get(attribute) ?? null
      if (op === "hasAttribute") return target.attrs.has(attribute)
      if (attribute.startsWith("on") || attribute === "slot") throw new Unsupported(site, `Mutation of '${attribute}' needs handler or flat-tree modeling.`)
      if (op === "toggleAttribute") {
        const set = args[1] === undefined ? !target.attrs.has(attribute) : Boolean(args[1])
        if (!set) this.tree.attr(target, attribute, undefined)
        else if (!target.attrs.has(attribute)) this.tree.attr(target, attribute, "")
        return set
      }
      this.tree.attr(target, attribute, op === "setAttribute" ? string(1) : undefined)
      return undefined
    }
    if (op === "appendChild" || op === "insertBefore") {
      const child = element()
      this.tree.insert(target, child, op === "insertBefore" && args[1] != null ? element(1) : undefined)
      return child
    }
    if (op === "removeChild" || op === "remove") {
      const child = op === "remove" ? target : element()
      if (op === "removeChild" && child.parent !== target) throw new JsError("NotFoundError: node is not a child.")
      this.tree.detach(child)
      return op === "removeChild" ? child : undefined
    }
    if (op === "append" || op === "prepend" || op === "replaceChildren" || op === "before" || op === "after" || op === "replaceWith") {
      const adjacent = op === "before" || op === "after" || op === "replaceWith"
      const parent = adjacent ? target.parent : target
      if (parent === undefined) return undefined
      const before = op === "prepend" ? target.children[0] : op === "before" ? target : adjacent ? parent.children[parent.children.indexOf(target) + 1] : undefined
      if (op === "replaceChildren") for (const child of [...target.children]) this.tree.detach(child)
      for (const item of args) {
        if (item instanceof DomNode) this.tree.insert(parent, item, before)
        else this.tree.dumpEffect(`insert text into ${parent.id}: ${expectString(item, site)}`)
      }
      if (op === "replaceWith" && !args.includes(target)) this.tree.detach(target)
      return undefined
    }
    if (op === "addEventListener" || op === "removeEventListener") {
      const type = string()
      if (op === "addEventListener") {
        this.events.add(target, type, args[1], args[2], site)
        this.schedule.listener(type, args[1])
      } else this.events.remove(target, type, args[1], args[2])
      return undefined
    }
    if (op === "dispatchEvent") {
      const event = args[0]
      if (!(event instanceof DomEvent)) throw new Unsupported(site, "Cannot resolve the dispatched Event.")
      event.origin = target
      return await this.events.dispatch(event)
    }
    if (op === "click") {
      if (!(["button", "input", "select", "textarea"].includes(target.tag) && target.attrs.has("disabled"))) {
        await this.events.dispatch(new DomEvent("click", target, true, true, true))
      }
      return undefined
    }
    return await this.overlay.call(target, op, args, site)
  }

  private classCall(target: DomNode, op: string, args: readonly Value[], site: CssSite): Value {
    const classes = new Set(classTokens(target.attrs.get("class") ?? ""))
    const values = args.map((item) => expectString(item, site))
    const first = values[0]
    if (op === "contains") return first !== undefined && classes.has(first)
    const typed = op === "toggle" ? values.slice(0, 1) : values
    if (typed.some((token) => token.length === 0 || classTokens(token)[0] !== token)) throw new JsError("InvalidCharacterError: class token contains whitespace or is empty.")
    let result: Value
    if (op === "add") for (const token of values) classes.add(token)
    else if (op === "remove") for (const token of values) classes.delete(token)
    else if (op === "toggle" && first !== undefined) {
      result = args[1] === undefined ? !classes.has(first) : Boolean(args[1])
      if (result) classes.add(first)
      else classes.delete(first)
    } else if (op === "replace" && first !== undefined && values[1] !== undefined) {
      result = classes.delete(first)
      if (result) classes.add(values[1])
    }
    this.tree.attr(target, "class", [...classes].join(" "))
    return result
  }

  private cssGet(target: DomNode, property: string, computed: boolean): Value {
    return computed ? computedStyle(this.styles, this.schedule.flush(), target, property) : serializedInlineProperty(target, property)
  }
}
