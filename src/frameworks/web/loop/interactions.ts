import type { Node } from "../../../lang/ts"
import { Opaque } from "../storage/model"
import { scalar } from "../storage/values"
import { LoopElement, LoopEvent, LoopTarget } from "./dom-values"
import type { LoopHost } from "./host"

const pointerEvents = new Set(["pointerdown", "mousedown", "pointerup", "mouseup", "blur", "focus", "focusout", "focusin", "click", "submit", "reset"])
const selectEvents = new Set(["input", "change"])

const reaches = (host: LoopHost, target: LoopTarget, types: ReadonlySet<string>): boolean => {
  for (let item: LoopTarget | undefined = target; item !== undefined;) {
    if (item.listeners.some((listener) => !listener.removed && types.has(listener.event))) return true
    item = item instanceof LoopElement ? item.parent : item === host.document ? host.window : undefined
  }
  return false
}

const isEditable = (element: LoopElement): boolean =>
  element.tag === "textarea" || (element.tag === "input" && ["text", "search", "tel", "url", "email", "password"].includes(element.attrs.get("type")?.toLowerCase() ?? "text"))

export class InteractionPlan {
  private readonly pointerTargets = new Set<string>()
  private readonly textTargets = new Set<string>()
  private readonly keyTargets = new Set<string>()
  private pointerQueued = false
  private textQueued = false
  private keyQueued = false

  constructor(
    readonly host: LoopHost,
    readonly anchor: Node
  ) {}

  queue(): void {
    const { host, anchor } = this
    const { tree, realm, vm, events, loop } = host
    const site = vm.site(anchor)
    if (!this.pointerQueued && events.knownTargets.some((target) => target.listeners.some((listener) => !listener.removed && pointerEvents.has(listener.event)))) {
      tree.styles?.requireHitProfile(anchor)
      const controls = tree.pointerTargets()
      const candidates = controls.filter((target) => reaches(host, target, pointerEvents) || tree.focusTarget !== undefined)
      if (candidates.length === 0 && reaches(host, tree.body, pointerEvents)) candidates.push(tree.body)
      const identity = candidates.map(({ id }) => id).join(",")
      if (identity !== "" && !this.pointerTargets.has(identity)) {
        this.pointerTargets.add(identity)
        const pointer = loop.choose([undefined, ...candidates], "input", "pointer gesture:" + identity)
        if (pointer !== undefined) {
          this.pointerQueued = true
          host.dom.interaction(pointer, anchor, realm)
        }
      }
    }
    const keyTarget = tree.focusTarget ?? tree.body
    const keyIdentity = String(keyTarget.id)
    if (!this.keyQueued && !this.keyTargets.has(keyIdentity) && reaches(host, keyTarget, new Set(["keydown", "keyup"]))) {
      this.keyTargets.add(keyIdentity)
      const key = loop.choose([undefined, "Escape", "Enter", "a"], "input", "keyboard gesture:" + keyIdentity)
      const dispatch = (type: string) =>
        async function* () {
          const target = tree.focusTarget ?? tree.body
          const event = new LoopEvent(type, true, true, true)
          event.setProperty("key", scalar(key))
          event.setProperty("code", scalar(key === "a" ? "KeyA" : key))
          yield* events.dispatch(target, event, realm, true)
        }
      if (key !== undefined) {
        this.keyQueued = true
        loop.enqueue(
          realm,
          "UserInteraction",
          "Keyboard press",
          async function* () {
            yield* dispatch("keydown")()
            if (!loop.stopped) loop.enqueue(realm, "UserInteraction", "Keyboard release", dispatch("keyup"), { site })
          },
          { site }
        )
      }
    }
    if (this.textQueued) return
    const targets = tree.descendants().filter((element) => reaches(host, element, selectEvents) && tree.pointerEligible(element))
    const editable = targets.filter(isEditable)
    if (targets.some((element) => ["select", "textarea", "input"].includes(element.tag) && !isEditable(element)))
      throw new Opaque(anchor, "Trusted input for a non-text form control requires its native value-change model.")
    const editIdentity = editable.map(({ id }) => id).join(",")
    if (editIdentity === "" || this.textTargets.has(editIdentity)) return
    this.textTargets.add(editIdentity)
    const edit = loop.choose([undefined, ...editable], "input", "edit text control:" + editIdentity)
    if (edit === undefined) return
    this.textQueued = true
    loop.enqueue(
      realm,
      "UserInteraction",
      "Edit text control",
      async function* () {
        if (!tree.pointerEligible(edit)) return
        yield* tree.focus(edit, true)
        if (!edit.linked || loop.stopped) return
        const previous = edit.properties.get("value")
        const text = previous !== undefined && "kind" in previous && previous.raw === "entry" ? "other entry" : "entry"
        edit.setProperty("value", scalar(text))
        const input = new LoopEvent("input", true, false, true, scalar(text))
        input.setProperty("inputType", scalar("insertText"))
        yield* events.dispatch(edit, input, realm, true)
        if (!loop.stopped && edit.linked) {
          loop.enqueue(
            realm,
            "UserInteraction",
            "Commit text control",
            async function* () {
              if (edit.linked) yield* events.dispatch(edit, new LoopEvent("change", true, false, true), realm, true)
            },
            { site }
          )
        }
      },
      { site }
    )
  }
}
