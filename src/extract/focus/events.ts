import type { Node } from "../../lang/ts"
import { FOCUS_BODY, FOCUS_BROWSER, type FocusLifecycleStep } from "../../check/focus/lifecycle"
import { active, browserBoundary, DOCUMENT, inputType, isChecked, isInside, radioGroup, reachableHost, tabOrder, topModal, WINDOW } from "./dom"
import { eventFor, FocusUnsupported, host, scalar, truth, type FocusEvent, type HostNode, type Listener, type Overlay, type Runtime, type Value } from "./runtime"

export type Action = Pick<FocusLifecycleStep, "event" | "action"> & { readonly target?: string; readonly key?: string }
const KEY_ACTIONS: readonly Action[] = [
  { event: "Tab", action: "tab", key: "Tab" },
  { event: "Shift+Tab", action: "shift-tab", key: "Tab" },
  { event: "Escape", action: "escape", key: "Escape" },
  { event: "Enter", action: "activate", key: "Enter" },
  { event: "Space", action: "activate", key: " " },
  ...["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown", "Home", "End"].map<Action>((key) => ({ event: key, action: "activate", key })),
]
export const actions = (rt: Runtime, listeners: readonly Listener[]): readonly Action[] => {
  const native = topModal(rt.view, rt.state)?.driver === "native"
  const keyboard = native ? [] : KEY_ACTIONS
  const presses = [...rt.view.hosts.values()]
    .filter((node) => node.family === "native" && node.activatable && reachableHost(rt.view, rt.state, node))
    .map<Action>((node) => ({ event: `Press ${node.label}`, action: "activate", target: node.id }))
  const monitor = topModal(rt.view, rt.state)
  const canClick = (node: HostNode) => {
    if (node.family !== "dom" || node.disabled || !reachableHost(rt.view, rt.state, node) || (monitor && !isInside(rt.view, node.id, monitor.id))) return false
    const pointer = ["onPointerDown", "onPointerUp", "onMouseDown", "onMouseUp", "onClick"]
    return node.activatable || pointer.some((attr) => node.attrs.has(attr)) || listeners.some((listener) => listener.event === "pointerdown" || listener.event === "click")
  }
  const clicks = native ? [] : [...rt.view.hosts.values()].filter(canClick).map<Action>((node) => ({ event: `Click ${node.label}`, action: "pointer", target: node.id }))
  const backdrop: Action[] = monitor && monitor.driver !== "aria" && monitor.driver !== "native" ? [{ event: "Click dialog backdrop", action: "pointer" }] : []
  return native ? [...presses, { event: "Android Back / TV Menu", action: "request-close" }] : [...keyboard, ...presses, ...clicks, ...backdrop]
}

const route = (rt: Runtime, target: string): string[] => {
  const path = [target]
  let parent = rt.view.hosts.get(target)?.eventParent
  while (parent !== undefined) {
    path.push(parent)
    parent = rt.view.hosts.get(parent)?.eventParent
  }
  if (!path.includes(DOCUMENT)) path.push(DOCUMENT)
  if (!path.includes(WINDOW)) path.push(WINDOW)
  return path
}

const domEvent = new Map([
  ["onClick", "click"],
  ["onKeyDown", "keydown"],
  ["onKeyUp", "keyup"],
  ["onCancel", "cancel"],
  ["onClose", "close"],
  ["onPointerDown", "pointerdown"],
  ["onPointerUp", "pointerup"],
  ["onMouseDown", "mousedown"],
  ["onMouseUp", "mouseup"],
  ["onSubmit", "submit"],
  ["onFocus", "focusin"],
  ["onBlur", "focusout"],
  ["onChange", "change"],
  ["onInput", "input"],
])
export const callHandler = async (rt: Runtime, callback: Value, args: readonly Value[], at: Node): Promise<void> => {
  if (callback != null) await rt.call(callback, args, at)
}

export const dispatch = async (
  rt: Runtime,
  listeners: readonly Listener[],
  attr: string,
  event: FocusEvent,
  at: Node,
  nativeBubble = true,
  beforeHandler?: (id: string, capture: boolean) => Promise<unknown>
): Promise<void> => {
  const path = route(rt, event.target.id)
  const run = async (id: string, capture: boolean): Promise<void> => {
    event.currentTarget = host(id)
    const node = rt.view.hosts.get(id)
    const name = domEvent.get(attr)
    await beforeHandler?.(id, capture)
    if (name !== undefined && (nativeBubble || capture || id === event.target.id)) {
      for (const listener of listeners) {
        if (listener.target !== id || listener.event !== name || listener.capture !== capture) continue
        await callHandler(rt, listener.callback, [event], node?.at ?? at)
        if (event.immediate) return
      }
    }
    await callHandler(rt, node?.attrs.get(capture ? `${attr}Capture` : attr), [event], node?.at ?? at)
  }
  for (const id of [...path].reverse()) {
    await run(id, true)
    if (event.stopped && id !== event.target.id) return
  }
  if (event.immediate) return
  const reactBubble = nativeBubble || attr === "onCancel" || attr === "onClose"
  for (const id of reactBubble ? path : path.slice(0, 1)) {
    await run(id, false)
    if (event.stopped) break
  }
}

export const requestChange = async (rt: Runtime, id: string, value: boolean, at: Node): Promise<void> => {
  const descriptor = rt.view.compounds.get(id)
  if (!descriptor) throw new FocusUnsupported(at, "Cannot locate the dialog state selected by this control.")
  if (descriptor.active === value) return
  if (descriptor.binding !== undefined) await rt.queueState(descriptor.binding, value, at)
  await callHandler(rt, descriptor.onChange, [value], at)
}

const currentLayer = (rt: Runtime, where: (overlay: Overlay) => boolean): Overlay | undefined => {
  for (let i = rt.state.activation.length - 1; i >= 0; i--) {
    const overlay = rt.view.overlays.get(rt.state.activation[i]!)
    if (overlay && active(rt.view, rt.state, overlay) && where(overlay)) return overlay
  }
  return undefined
}

const radixEscape = async (rt: Runtime, event: FocusEvent, listeners: readonly Listener[]): Promise<void> => {
  const overlay = currentLayer(rt, (item) => item.driver === "radix" || item.driver === "alert")
  const top = topModal(rt.view, rt.state)
  if (!overlay || (top !== undefined && top.id !== overlay.id && !isInside(rt.view, overlay.root, top.id))) return
  const at = rt.view.hosts.get(overlay.root)?.at
  if (!at) return
  if (listeners.some((listener) => listener.event === "keydown" && listener.target === DOCUMENT && listener.capture)) {
    throw new FocusUnsupported(at, "Radix Escape and an authored document capture handler may run in either registration order.")
  }
  event.currentTarget = host(DOCUMENT)
  await callHandler(rt, overlay.attrs.get("onEscapeKeyDown"), [event], at)
  if (!event.prevented) {
    event.prevented = true
    await requestChange(rt, overlay.compound ?? "", false, at)
  }
}

const headlessEscape = async (rt: Runtime, event: FocusEvent, at: Node, listeners: readonly Listener[]): Promise<void> => {
  const overlay = topModal(rt.view, rt.state)
  if (overlay?.driver !== "headless" || event.prevented) return
  if (listeners.some((listener) => listener.event === "keydown" && listener.target === WINDOW && !listener.capture)) {
    throw new FocusUnsupported(at, "Headless UI Escape and an authored window listener may run in either registration order.")
  }
  event.prevented = true
  event.stopped = true
  await callHandler(rt, overlay.onChange, [false], at)
}

const afterEscape = async (rt: Runtime, at: Node): Promise<void> => {
  const overlay = currentLayer(rt, (item) => item.driver !== "aria")
  const top = topModal(rt.view, rt.state)
  if (!overlay || (top !== undefined && top.id !== overlay.id && !isInside(rt.view, overlay.root, top.id))) return
  if (overlay.driver === "html") {
    const closedBy = String(scalar(overlay.attrs.get("closedby") ?? overlay.attrs.get("closedBy"), at) ?? "").toLowerCase()
    if (closedBy === "none" || (closedBy !== "any" && closedBy !== "closerequest" && rt.state.dialogs.get(overlay.id)?.mode !== "modal")) return
    await rt.close(overlay.id, true, at)
  }
}

const defaultTab = async (rt: Runtime, reverse: boolean): Promise<void> => {
  const list = tabOrder(rt.view, rt.state, reverse)
  const focus = rt.state.focus
  const boundary = browserBoundary(rt.view, rt.state)
  const index = list.findIndex((node) => node.id === focus)
  const radix = currentLayer(rt, (overlay) => (overlay.driver === "radix" || overlay.driver === "alert") && isInside(rt.view, focus, overlay.id))
  const physical = [...rt.view.hosts.keys()]
  const offset = physical.indexOf(focus)
  let next: HostNode | undefined
  if (index !== -1) next = list[index + (reverse ? -1 : 1)]
  else if (focus === FOCUS_BODY || focus === FOCUS_BROWSER || offset === -1) next = reverse ? list.at(-1) : list[0]
  else {
    const eligible = list.filter((node) => (reverse ? physical.indexOf(node.id) < offset : physical.indexOf(node.id) > offset))
    next = reverse ? eligible.at(-1) : eligible[0]
  }
  if (radix) {
    const inside = list.filter((node) => isInside(rt.view, node.id, radix.id))
    const end = reverse ? inside[0] : inside.at(-1)
    if (focus === end?.id || (next && !isInside(rt.view, next.id, radix.id) && radix.mode === "modal")) next = reverse ? inside.at(-1) : inside[0]
  }
  if (!next && boundary && boundary.driver !== "html") {
    next = reverse ? list.at(-1) : list[0]
    if (!next && isInside(rt.view, focus, boundary.id)) return
  }
  await rt.focus(next?.id ?? FOCUS_BROWSER)
}

/** HTML checkable controls update their checked property before dispatching click. */
const checkableActivation = (rt: Runtime, node: HostNode): Map<string, boolean> | undefined => {
  const type = inputType(node)
  if (node.tag !== "input" || (type !== "checkbox" && type !== "radio")) return undefined
  const wasChecked = isChecked(rt.view, rt.state, node)
  if (type === "radio" && wasChecked) return undefined
  const previous = new Map(rt.state.checked)
  const group = radioGroup(node)
  if (group !== undefined)
    for (const item of rt.view.hosts.values()) {
      if (radioGroup(item) === group) rt.state.checked.set(item.id, false)
    }
  rt.state.checked.set(node.id, !wasChecked)
  return previous
}

const activate = async (rt: Runtime, listeners: readonly Listener[], node: HostNode, pointer = false): Promise<void> => {
  if ((!pointer && !node.activatable) || node.disabled || !reachableHost(rt.view, rt.state, node)) return
  const beforeChecked = checkableActivation(rt, node)
  const event = eventFor(node.id)
  await dispatch(rt, listeners, node.family === "native" ? "onPress" : "onClick", event, node.at, node.family !== "native")
  if (event.prevented) {
    if (beforeChecked) {
      rt.state.checked.clear()
      for (const [id, state] of beforeChecked) rt.state.checked.set(id, state)
    }
    return
  }
  if (beforeChecked) {
    await dispatch(rt, listeners, "onInput", eventFor(node.id), node.at)
    await dispatch(rt, listeners, "onChange", eventFor(node.id), node.at)
    for (const [id] of rt.state.checked) if (rt.view.hosts.get(id)?.attrs.has("checked")) rt.state.checked.delete(id)
  }
  if (node.role === "trigger" && node.compound) {
    const open = rt.view.compounds.get(node.compound)?.active
    await requestChange(rt, node.compound, !open, node.at)
  } else if (node.role === "close") {
    if (node.compound) await requestChange(rt, node.compound, false, node.at)
    else if (node.overlay) {
      const overlay = rt.view.overlays.get(node.overlay)
      if (overlay?.driver === "headless") await callHandler(rt, overlay.onChange, [false], node.at)
    }
  }
  const command = scalar(node.attrs.get("command"), node.at)
  const targetId = scalar(node.attrs.get("commandFor") ?? node.attrs.get("commandfor"), node.at)
  if (typeof command === "string" && typeof targetId === "string") {
    const dialog = [...rt.view.overlays.values()].find((item) => item.driver === "html" && rt.view.hosts.get(item.root)?.attrs.get("id") === targetId)
    if (dialog && command === "show-modal") await rt.open(dialog.id, "modal", node.at)
    if (dialog && (command === "close" || command === "request-close")) await rt.close(dialog.id, command === "request-close", node.at)
  }
  if (node.tag === "summary") throw new FocusUnsupported(node.at, "Toggling a details element can change the rendered focus order.")
  if (node.tag === "a" && scalar(node.attrs.get("href"), node.at) != null) throw new FocusUnsupported(node.at, "Following a link may change the document and its focus state.")
  const type = inputType(node)
  if ((node.tag !== "button" && node.tag !== "input") || (type !== "submit" && type !== "image")) return
  await submit(rt, listeners, node)
}

const submit = async (rt: Runtime, listeners: readonly Listener[], node: HostNode): Promise<void> => {
  const formId = scalar(node.attrs.get("form"), node.at)
  const form =
    typeof formId === "string"
      ? [...rt.view.hosts.values()].find((item) => item.tag === "form" && item.attrs.get("id") === formId)
      : node.form
        ? rt.view.hosts.get(node.form)
        : undefined
  if (!form) return
  const method = String(scalar(node.attrs.get("formMethod") ?? form.attrs.get("method"), form.at) ?? "get").toLowerCase()
  if (!truth(node.attrs.get("formNoValidate") ?? form.attrs.get("noValidate"), form.at)) {
    const constrained = [...rt.view.hosts.values()].some(
      (item) =>
        item.form === form.id &&
        !item.disabled &&
        (item.attrs.has("required") || item.attrs.has("pattern") || item.attrs.has("min") || item.attrs.has("max") || item.attrs.has("minLength") || item.attrs.has("maxLength"))
    )
    if (constrained) throw new FocusUnsupported(form.at, "Form validation can block the dialog's submit transition.")
  }
  const submit = eventFor(form.id)
  await dispatch(rt, listeners, "onSubmit", submit, form.at)
  if (submit.prevented) return
  if (method !== "dialog") throw new FocusUnsupported(form.at, "Form submission may navigate outside the modeled document.")
  let scope = form.overlay
  while (scope) {
    const overlay = rt.view.overlays.get(scope)
    if (overlay?.driver === "html") {
      await rt.close(scope, false, form.at)
      return
    }
    scope = overlay?.parent
  }
}

const backdropClick = async (rt: Runtime, at: Node): Promise<void> => {
  const overlay = topModal(rt.view, rt.state)
  if (!overlay) return
  if (overlay.driver === "html") {
    if (overlay.attrs.get("closedby") === "any" || overlay.attrs.get("closedBy") === "any") await rt.close(overlay.id, true, at)
    return
  }
  if (overlay.driver === "alert" || overlay.driver === "native" || overlay.driver === "aria") return
  const event = eventFor(overlay.root)
  await callHandler(rt, overlay.attrs.get("onPointerDownOutside"), [event], at)
  await callHandler(rt, overlay.attrs.get("onInteractOutside"), [event], at)
  if (event.prevented) return
  if (overlay.driver === "headless") await callHandler(rt, overlay.onChange, [false], at)
  else await requestChange(rt, overlay.compound ?? "", false, at)
}

const pointerClick = async (rt: Runtime, listeners: readonly Listener[], target: string): Promise<void> => {
  const node = rt.view.hosts.get(target)
  if (!node) return
  const down = eventFor(target)
  await dispatch(rt, listeners, "onPointerDown", down, node.at)
  if (!down.prevented) {
    const mouse = eventFor(target)
    await dispatch(rt, listeners, "onMouseDown", mouse, node.at)
    if (!mouse.prevented && node.focusable) await rt.focus(target)
  }
  await dispatch(rt, listeners, "onPointerUp", eventFor(target), node.at)
  if (!down.prevented) await dispatch(rt, listeners, "onMouseUp", eventFor(target), node.at)
  await activate(rt, listeners, node, true)
}

export const perform = async (initial: Runtime, listeners: readonly Listener[], action: Action, at: Node, commit: () => Runtime | Promise<Runtime>): Promise<void> => {
  let rt = initial
  if (action.action === "request-close") {
    const overlay = topModal(rt.view, rt.state)
    if (overlay?.driver === "native") await callHandler(rt, overlay.onChange, [eventFor(overlay.root)], rt.view.hosts.get(overlay.root)?.at ?? at)
    return
  }
  if (action.action === "pointer") {
    if (action.target === undefined) await backdropClick(rt, at)
    else await pointerClick(rt, listeners, action.target)
    return
  }
  if (action.target !== undefined) {
    const node = rt.view.hosts.get(action.target)
    if (node) await activate(rt, listeners, node)
    return
  }
  const target = rt.state.focus
  const key = action.key
  if (target === FOCUS_BROWSER) {
    if (action.action === "tab" || action.action === "shift-tab") await defaultTab(rt, action.action === "shift-tab")
    return
  }
  const down = eventFor(target, key, action.action === "shift-tab")
  await dispatch(rt, listeners, "onKeyDown", down, at, true, async (id, capture) => {
    if (action.action !== "escape") return
    if (id === DOCUMENT && capture) await radixEscape(rt, down, listeners)
    if (id === WINDOW && !capture) await headlessEscape(rt, down, at, listeners)
  })
  if (!down.prevented) {
    if (action.action === "tab" || action.action === "shift-tab") await defaultTab(rt, action.action === "shift-tab")
    if (action.action === "escape") await afterEscape(rt, at)
    const node = rt.view.hosts.get(target)
    if (key === "Enter" && node && !(node.tag === "input" && ["checkbox", "radio"].includes(inputType(node)))) {
      if (node.tag === "input" && !node.activatable) {
        const defaultButton = [...rt.view.hosts.values()].find(
          (candidate) => node.form !== undefined && candidate.form === node.form && (candidate.tag === "button" || candidate.tag === "input") && inputType(candidate) === "submit"
        )
        if (defaultButton) await activate(rt, listeners, defaultButton)
      } else await activate(rt, listeners, node)
    }
    if (node && key?.startsWith("Arrow") && radioGroup(node) !== undefined) {
      const radios = [...rt.view.hosts.values()].filter(
        (candidate) => radioGroup(candidate) === radioGroup(node) && candidate.focusable && reachableHost(rt.view, rt.state, candidate)
      )
      const index = radios.findIndex((item) => item.id === node.id)
      const next = radios[(index + (key === "ArrowUp" || key === "ArrowLeft" ? radios.length - 1 : 1)) % radios.length]
      if (next) {
        await rt.focus(next.id)
        await activate(rt, listeners, next)
      }
    }
    if (
      node &&
      (node.tag === "input" || node.tag === "textarea" || node.tag === "select" || node.attrs.has("contentEditable")) &&
      (key === " " || key?.startsWith("Arrow")) &&
      !node.activatable &&
      (node.attrs.has("onChange") || node.attrs.has("onInput"))
    ) {
      throw new FocusUnsupported(node.at, "Editing this control can change dialog state through an unrestricted input value.")
    }
  }
  rt = await commit()
  if (rt.state.focus === FOCUS_BROWSER) return
  const up = eventFor(rt.state.focus, key, action.action === "shift-tab")
  await dispatch(rt, listeners, "onKeyUp", up, at)
  const node = rt.view.hosts.get(target)
  if (key === " " && !down.prevented && !up.prevented && node && node.tag !== "a" && rt.state.focus === target) await activate(rt, listeners, node)
}
