import type { Node } from "../../../lang/ts"
import { Opaque } from "../storage/model"
import { Builtin, ListValue, RecordValue, ScriptThrow, isScalar, scalar, string, truth, undef, type Run, type Value } from "../storage/values"
import type { Frame } from "../storage/vm"
import { LoopDataset, LoopElement, LoopEvent, LoopStyle, LoopTarget, field } from "./dom-values"
import { LoopPort } from "./host-async"
import type { LoopHost } from "./host"
import { MutationHandle, ResizeHandle } from "./observers"
import type { Site } from "./model"

const targets = new Set(["addEventListener", "removeEventListener", "dispatchEvent"])
const elementMethods = new Set([
  "appendChild",
  "append",
  "removeChild",
  "remove",
  "contains",
  "querySelector",
  "querySelectorAll",
  "getAttribute",
  "hasAttribute",
  "setAttribute",
  "removeAttribute",
  "focus",
  "blur",
  "click",
  "getBoundingClientRect",
])
const docMethods = new Set(["createElement", "createTextNode", "getElementById", "querySelector", "querySelectorAll", "hasFocus"])
const portMethods = new Set(["start", "close", "postMessage"])
const observerMethods = new Set(["observe", "unobserve", "disconnect", "takeRecords"])
const eventMethods = new Set(["preventDefault", "stopPropagation", "stopImmediatePropagation"])

export interface ClickCheck {
  readonly site: Site
  readonly target: number
  readonly deliveries: readonly number[]
  readonly before: boolean
  readonly after: boolean
  readonly events: readonly string[]
}

export class LoopDomApi {
  readonly clickChecks: ClickCheck[] = []
  private readonly programmaticClicks = new Set<LoopElement>()

  constructor(readonly host: LoopHost) {}

  get vm(): LoopHost["vm"] {
    return this.host.vm
  }

  get(receiver: Value, key: string, node: Node): Value | undefined {
    if (receiver instanceof LoopEvent) return eventMethods.has(key) ? this.host.method("dom." + key) : receiver.read(key)
    if ((receiver instanceof MutationHandle || receiver instanceof ResizeHandle) && observerMethods.has(key)) return this.host.method("dom." + key)
    if (receiver instanceof LoopDataset) return scalar(receiver.element.attrs.get(receiver.attribute(key)))
    if (receiver instanceof LoopStyle) {
      if (key === "setProperty" || key === "getPropertyValue" || key === "removeProperty") return this.host.method("dom." + key)
      if (key === "cssText") return scalar(receiver.inline)
      const property = [...key].map((ch) => (ch >= "A" && ch <= "Z" ? "-" + ch.toLowerCase() : ch)).join("")
      return scalar(receiver.declarations.get(property) ?? "")
    }
    if (!(receiver instanceof LoopTarget)) return undefined
    if (targets.has(key)) return this.host.method("dom." + key)
    if (key.startsWith("on")) return receiver.listeners.find((item) => !item.removed && item.property && item.event === key.slice(2))?.callback ?? scalar(null)
    if (receiver === this.host.document) {
      if (docMethods.has(key)) return this.host.method("dom." + key)
      if (key === "body") return this.host.tree.body
      if (key === "head") return this.host.tree.head
      if (key === "documentElement") return this.host.tree.html
      if (key === "activeElement") return this.host.tree.focusTarget ?? this.host.tree.body
      if (key === "visibilityState") return scalar("visible")
      if (key === "hidden") return scalar(false)
      if (key === "readyState") return scalar(this.host.ready)
      if (key === "defaultView") return this.host.window
    }
    if (receiver instanceof LoopElement) {
      if (elementMethods.has(key)) return this.host.method("dom." + key)
      const value = this.host.tree.get(receiver, key, node)
      if (value === undefined) throw new Opaque(node, "Element property " + key + " has unavailable DOM semantics.")
      return value
    }
    if (receiver instanceof LoopPort && portMethods.has(key)) return this.host.method("dom." + key)
    return undefined
  }

  set(receiver: Value, key: string, value: Value, node: Node): boolean {
    if (receiver instanceof LoopTarget && key.startsWith("on")) {
      this.host.events.listen(receiver, key.slice(2), value, undef, node, true)
      if (receiver instanceof LoopPort && key === "onmessage" && this.vm.callable(value)) receiver.started = true
      return true
    }
    if (receiver instanceof LoopDataset) {
      if ([...key].some((ch, index) => ch === "-" && key[index + 1] !== undefined && key[index + 1]! >= "a" && key[index + 1]! <= "z"))
        throw new ScriptThrow(undefined, "SyntaxError", "This dataset property cannot be converted to a data attribute.")
      this.host.tree.setAttribute(receiver.element, receiver.attribute(key), string(value, node))
      return true
    }
    if (receiver instanceof LoopStyle) {
      this.host.tree.setStyle(receiver, key, string(value, node), node)
      return true
    }
    return receiver instanceof LoopElement && this.host.tree.set(receiver, key, value, node)
  }

  create(name: string, args: readonly Value[], node: Node, frame: Frame): Value | undefined {
    const first = args[0] ?? undef
    if (name === "EventTarget") return new LoopTarget("EventTarget", this.host.allocate())
    if (name === "MutationObserver") return this.host.observers.createMutation(first, node, frame.realm)
    if (name === "ResizeObserver") return this.host.observers.createResize(first, node, frame.realm)
    if (["Event", "CustomEvent", "MouseEvent", "PointerEvent", "FocusEvent", "MessageEvent"].includes(name)) {
      const options = args[1] ?? undef
      const bubbles = truth(field(options, "bubbles") ?? undef, node)
      const cancelable = truth(field(options, "cancelable") ?? undef, node)
      return new LoopEvent(string(first, node), bubbles, cancelable, false, field(options, "data") ?? field(options, "detail") ?? undef)
    }
    return undefined
  }

  async *call(target: Builtin, args: readonly Value[], receiver: Value, node: Node, frame: Frame): Run {
    const name = target.name.slice("dom.".length)
    const first = args[0] ?? undef
    const second = args[1] ?? undef
    const third = args[2] ?? undef
    const { tree, events, observers } = this.host
    const actual = isScalar(receiver) && receiver.raw === undefined && targets.has(name) ? this.host.window : receiver
    if (actual instanceof LoopTarget) {
      if (name === "addEventListener") {
        events.listen(actual, string(first, node), second, third, node)
        return undef
      }
      if (name === "removeEventListener") {
        events.remove(actual, string(first, node), second, third, node)
        return undef
      }
      if (name === "dispatchEvent") {
        if (!(first instanceof LoopEvent)) throw new ScriptThrow(undefined, "TypeError", "dispatchEvent requires a DOM Event.")
        return scalar(yield* events.dispatch(actual, first, frame.realm))
      }
    }
    if (actual instanceof LoopEvent) {
      if (name === "preventDefault" && actual.cancelable && !actual.passive) actual.prevented = true
      if (name === "stopPropagation" || name === "stopImmediatePropagation") actual.stopped = true
      if (name === "stopImmediatePropagation") actual.immediatelyStopped = true
      return undef
    }
    if (actual instanceof LoopStyle) {
      const key = string(first, node)
      const old = actual.declarations.get(key) ?? ""
      if (name === "getPropertyValue") return scalar(old)
      if (name === "removeProperty") {
        tree.setStyle(actual, key, "", node)
        return scalar(old)
      }
      if (name === "setProperty") {
        if (!isScalar(third) || (third.raw !== undefined && third.raw !== "")) throw new Opaque(node, "CSS priorities need a computed-style cascade.")
        tree.setStyle(actual, key, string(second, node), node)
        return undef
      }
    }
    if (actual instanceof LoopPort) {
      if (name === "start" && !actual.closed) actual.started = true
      else if (name === "close") actual.closed = true
      else if (name === "postMessage") this.host.asynchronous.post(actual, first, second, node, frame.realm)
      return undef
    }
    if (actual instanceof MutationHandle) {
      if (name === "disconnect") observers.disconnectMutation(actual)
      else if (name === "takeRecords") return new ListValue(actual.records.splice(0).map(({ record }) => record))
      else if (name === "observe" && first instanceof LoopElement) observers.observeMutation(actual, first, second, node)
      else throw new ScriptThrow(undefined, "TypeError", "MutationObserver requires a local node receiver.")
      return undef
    }
    if (actual instanceof ResizeHandle) {
      if (name === "disconnect") actual.observations.clear()
      else if (name === "observe" && first instanceof LoopElement) observers.observeResize(actual, first, second, node)
      else if (name === "unobserve" && first instanceof LoopElement) actual.observations.delete(first)
      else throw new ScriptThrow(undefined, "TypeError", "ResizeObserver requires a local element receiver.")
      return undef
    }
    if (actual === this.host.document) {
      if (name === "createElement") {
        const tag = string(first, node)
        if (tag.includes("-") || ["iframe", "script", "object", "portal", "link", "img", "audio", "video", "source", "embed"].includes(tag.toLowerCase()))
          throw new Opaque(node, "This element needs generated, resource-loading, or multi-document behavior.")
        return tree.make(tag)
      }
      if (name === "createTextNode") {
        const result = tree.make("#text")
        result.text = string(first, node)
        return result
      }
      if (name === "hasFocus") return scalar(true)
      if (name === "getElementById") return tree.idElement(string(first, node)) ?? scalar(null)
    }
    if (actual === this.host.document || actual instanceof LoopElement) {
      if (name === "querySelector" || name === "querySelectorAll") {
        const items = tree.query(string(first, node), node, actual instanceof LoopElement ? actual : undefined, !(actual instanceof LoopElement))
        return name === "querySelector" ? (items[0] ?? scalar(null)) : new ListValue(items)
      }
    }
    if (!(actual instanceof LoopElement)) throw new ScriptThrow(undefined, "TypeError", "The DOM method needs its native receiver.")
    if (name === "focus" || name === "blur") {
      if (name === "focus" || tree.focusTarget === actual) yield* tree.focus(name === "focus" ? actual : undefined)
      return undef
    }
    if (name === "click") {
      if (!tree.enabled(actual) || this.programmaticClicks.has(actual)) return undef
      this.programmaticClicks.add(actual)
      try {
        yield* this.click(actual, frame.realm, node, false)
      } finally {
        this.programmaticClicks.delete(actual)
      }
      return undef
    }
    if (name === "getBoundingClientRect") {
      const [width, height] = observers.size(actual, node)
      const rect = new RecordValue("DOMRect")
      rect.setProperty("width", scalar(width))
      rect.setProperty("height", scalar(height))
      return rect
    }
    if (name === "contains") return scalar(first instanceof LoopElement && tree.descendants(actual).includes(first))
    if (name === "remove") {
      tree.remove(actual)
      return undef
    }
    if (name === "removeChild") {
      if (!(first instanceof LoopElement) || first.parent !== actual) throw new ScriptThrow(undefined, "NotFoundError", "The target is not a child.")
      tree.remove(first)
      return first
    }
    if (name === "append" || name === "appendChild") {
      for (const arg of name === "appendChild" ? [first] : args) {
        if (arg instanceof LoopElement) tree.append(actual, arg)
        else if (name === "append") {
          const text = tree.make("#text")
          text.text = string(arg, node)
          tree.append(actual, text)
        } else throw new ScriptThrow(undefined, "TypeError", "appendChild requires a Node.")
      }
      return name === "appendChild" ? first : undef
    }
    const key = string(first, node).toLowerCase()
    if (name === "getAttribute") return scalar(actual.attrs.get(key) ?? null)
    if (name === "hasAttribute") return scalar(actual.attrs.has(key))
    if (name === "setAttribute" || name === "removeAttribute") {
      if (key.startsWith("on")) throw new Opaque(node, "Inline handler source requires dynamic script compilation.")
      tree.setAttribute(actual, key, name === "removeAttribute" ? undefined : string(second, node))
      return undef
    }
    throw new Opaque(node, "The DOM method is outside the browser event model.")
  }

  async *click(target: LoopElement, realm: Frame["realm"], node: Node, trusted: boolean): Run<void> {
    const proceed = yield* this.host.events.dispatch(target, new LoopEvent("click", true, true, trusted), realm, trusted)
    if (!proceed || this.vm.loop.stopped) return
    const href = target.tag === "a" ? target.attrs.get("href") : undefined
    if (href !== undefined) this.host.navigate(href, node)
    if (target.tag === "button" || target.tag === "input") yield* this.controlDefault(target, realm, node, trusted)
  }

  private async *controlDefault(target: LoopElement, realm: Frame["realm"], node: Node, trusted: boolean): Run<void> {
    const type = target.attrs.get("type")?.toLowerCase() ?? (target.tag === "button" ? "submit" : "text")
    if (type !== "submit" && type !== "reset") return
    let parent = target.parent
    while (parent instanceof LoopElement && parent.tag !== "form") parent = parent.parent
    const association = target.attrs.get("form")
    const form = association === undefined ? parent : this.host.tree.idElement(association)
    if (!(form instanceof LoopElement) || form.tag !== "form") return
    const controls = this.host.tree.descendants(form).filter((item) => ["input", "select", "textarea"].includes(item.tag))
    if (type === "reset") {
      const reset = yield* this.host.events.dispatch(form, new LoopEvent("reset", true, true, trusted), realm, trusted)
      if (reset) for (const control of controls) control.properties.delete("value")
      return
    }
    if (
      controls.some((item) => ["required", "pattern", "min", "max", "step", "minlength", "maxlength"].some((name) => item.attrs.has(name))) &&
      !form.attrs.has("novalidate") &&
      !target.attrs.has("formnovalidate")
    )
      throw new Opaque(node, "Default submit behavior needs the form's constraint-validation state.")
    const submit = new LoopEvent("submit", true, true, trusted)
    submit.setProperty("submitter", target)
    const proceed = yield* this.host.events.dispatch(form, submit, realm, trusted)
    if (!proceed || this.vm.loop.stopped) return
    const method = (target.attrs.get("formmethod") ?? form.attrs.get("method") ?? "get").toLowerCase()
    if (method === "dialog") return
    if (controls.some((item) => item.attrs.has("name"))) throw new Opaque(node, "Form submission needs the successful-control data set.")
    const action = target.attrs.get("formaction") ?? form.attrs.get("action") ?? this.host.url
    this.host.navigate(action, node)
  }

  interaction(target: LoopElement, node: Node, realm: Frame["realm"]): void {
    const host = this.host
    const expected = target.listeners.filter((listener) => !listener.removed && listener.event === "click")
    const site = expected[0]?.site ?? this.vm.site(node)
    this.vm.loop.enqueue(
      realm,
      "UserInteraction",
      "Pointer press",
      async function* (this: LoopDomApi) {
        host.tree.styles?.setPointer(target, target)
        if (!host.tree.pointerEligible(target)) {
          host.tree.styles?.setPointer(undefined, undefined)
          return
        }
        const start = host.vm.loop.transitions.length
        const down = yield* host.events.dispatch(target, new LoopEvent("pointerdown", true, true, true), realm, true)
        if (host.vm.loop.stopped) return
        if (down && target.linked) {
          const mouse = yield* host.events.dispatch(target, new LoopEvent("mousedown", true, true, true), realm, true)
          if (mouse && host.tree.canFocus(target)) yield* host.tree.focus(target, true)
        }
        if (host.vm.loop.stopped) return
        host.vm.loop.enqueue(
          realm,
          "UserInteraction",
          "Pointer release",
          async function* (this: LoopDomApi) {
            const deliveries: number[] = []
            host.tree.styles?.setPointer(target, undefined)
            const linked = host.tree.pointerEligible(target)
            const underPointer = linked ? target : host.tree.body
            yield* host.events.dispatch(underPointer, new LoopEvent("pointerup", true, true, true), realm, true)
            if (host.vm.loop.stopped) return
            if (down) yield* host.events.dispatch(underPointer, new LoopEvent("mouseup", true, true, true), realm, true)
            if (host.vm.loop.stopped) return
            if (host.tree.pointerEligible(target) && underPointer === target) {
              deliveries.push(target.id)
              yield* this.click(target, realm, node, true)
            } else {
              host.vm.loop.mark("pressed click target unavailable", site, { target: target.id, actual: underPointer.id, connected: target.linked })
              if (underPointer !== target && underPointer.linked) yield* this.click(underPointer, realm, node, true)
            }
            const events = host.vm.loop.transitions
              .slice(start)
              .filter((item) => item.operation.startsWith("dispatch "))
              .map((item) => item.operation.slice("dispatch ".length))
            for (const listener of expected) this.clickChecks.push({ site: listener.site, target: target.id, deliveries, before: true, after: target.linked, events })
          }.bind(this),
          { site }
        )
      }.bind(this),
      { site }
    )
  }
}
