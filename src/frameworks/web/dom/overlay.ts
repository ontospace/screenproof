import type { CssSite } from "../../../extract/css/syntax"
import { focusFacts, isFocusable, type FocusRequest } from "./focus"
import { DomNode, Unsupported, eventParents } from "./model"
import { DomEvent, JsError, RecordValue, type Value } from "./values"
import type { DomTree } from "./tree"
import type { DomStyles } from "./styles"
import type { Schedule } from "./schedule"
import type { DomEvents } from "./events"

export class DomOverlay {
  readonly requests: FocusRequest[] = []
  private readonly previous = new WeakMap<DomNode, DomNode>()
  constructor(
    readonly tree: DomTree,
    readonly styles: DomStyles,
    readonly schedule: Schedule,
    readonly events: DomEvents
  ) {}

  activeElement(scope: DomNode): DomNode | null {
    const focused = this.tree.focused
    if (focused === undefined) return scope.kind === "document" ? this.tree.body : null
    const path = eventParents(focused, true)
    const index = path.indexOf(scope)
    if (index < 0) return null
    const root = path.slice(0, index).findLast((item) => item.kind === "shadow")
    return root?.host ?? focused
  }

  private async focus(target: DomNode | undefined): Promise<void> {
    const current = this.tree.focused
    if (current === target) return
    this.tree.focused = target
    const send = async (node: DomNode, event: string, related: DomNode | undefined, bubbles: boolean): Promise<void> => {
      await this.events.dispatch(new DomEvent(event, node, bubbles, true, false, new Map([["relatedTarget", related ?? null]])))
    }
    if (current !== undefined) {
      this.tree.dumpEffect("blur " + current.id)
      await send(current, "blur", target, false)
      await send(current, "focusout", target, true)
    }
    if (target !== undefined) {
      this.tree.dumpEffect("focus " + target.id)
      await send(target, "focus", current, false)
      await send(target, "focusin", current, true)
    }
  }

  private async chooseFocus(overlay: DomNode, dialog: boolean): Promise<void> {
    const state = this.schedule.flush()
    const descendants = this.tree.descendants(overlay, true)
    const potential = [overlay, ...descendants]
    const eligible = (target: DomNode): boolean => isFocusable(focusFacts(this.styles, state, target))
    const auto = potential.find((item) => item.attrs.has("autofocus") && eligible(item))
    const target = auto ?? (dialog ? (descendants.find((item) => eligible(item) && Number(item.attrs.get("tabindex") ?? 0) >= 0) ?? overlay) : undefined)
    if (target !== undefined && eligible(target)) await this.focus(target)
  }

  private async restore(overlay: DomNode): Promise<void> {
    const target = this.previous.get(overlay)
    this.previous.delete(overlay)
    if (target !== undefined && this.tree.connected(target) && isFocusable(focusFacts(this.styles, this.schedule.flush(), target))) await this.focus(target)
    else if (this.tree.focused !== undefined && eventParents(this.tree.focused, true).includes(overlay)) await this.focus(undefined)
  }

  private async allowToggle(node: DomNode, showing: boolean): Promise<boolean> {
    if (this.events.listeners.some((item) => !item.removed && item.target === node && item.event === "toggle"))
      throw new Unsupported(node.site, "Overlay toggle listeners need a projected coalesced HTML toggle task.")
    const fields = new Map<string, Value>([
      ["oldState", showing ? "closed" : "open"],
      ["newState", showing ? "open" : "closed"],
    ])
    return await this.events.dispatch(new DomEvent("beforetoggle", node, false, false, showing, fields))
  }

  async call(target: DomNode, op: string, args: readonly Value[], site: CssSite): Promise<Value> {
    if (op === "focus" || op === "blur") {
      if (!this.tree.connected(target)) return undefined
      if (op === "blur") {
        if (this.tree.focused === target) await this.focus(undefined)
      } else {
        const state = this.schedule.flush()
        this.requests.push({ state, target, site })
        if (isFocusable(focusFacts(this.styles, state, target))) await this.focus(target)
      }
      return undefined
    }
    if ((op === "show" || op === "showModal" || op === "close") && target.tag === "dialog") {
      const wasOpen = target.attrs.has("open")
      const modal = this.tree.modal.has(target)
      if ((modal && op === "show") || (wasOpen && !modal && op === "showModal")) throw new JsError("InvalidStateError: a dialog is already open in the other mode.")
      if (op === "close") {
        if (!wasOpen) return undefined
        await this.allowToggle(target, false)
        this.tree.hideTop(target)
        this.tree.attr(target, "open", undefined)
        await this.restore(target)
        if (this.events.listeners.some((item) => !item.removed && item.target === target && item.event === "close"))
          throw new Unsupported(site, "A dialog close listener needs an HTML close task.")
      } else if (!wasOpen && (await this.allowToggle(target, true))) {
        if (this.tree.focused !== undefined) this.previous.set(target, this.tree.focused)
        if (op === "show") this.tree.attr(target, "open", "")
        else this.tree.showTop(target, true)
        await this.chooseFocus(target, true)
      }
      return undefined
    }
    if (op === "hidePopover" || op === "showPopover" || op === "togglePopover") {
      if (!target.attrs.has("popover")) throw new JsError("NotSupportedError: element is not a popover.")
      if (args[0] instanceof RecordValue) throw new Unsupported(site, "Popover invoker options need source activation state.")
      const open = this.tree.top.includes(target)
      const showing = op === "showPopover" || (op === "togglePopover" && (args[0] === undefined ? !open : Boolean(args[0])))
      if (showing !== open && (await this.allowToggle(target, showing))) {
        if (showing) {
          if (this.tree.focused !== undefined) this.previous.set(target, this.tree.focused)
          this.tree.showTop(target, false)
          await this.chooseFocus(target, false)
        } else {
          this.tree.hideTop(target)
          await this.restore(target)
        }
      }
      return op === "togglePopover" ? this.tree.top.includes(target) : undefined
    }
    throw new Unsupported(site, `'${op}' is unavailable for this DOM receiver.`)
  }
}
