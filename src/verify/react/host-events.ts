import { heapAlloc, heapKey } from "./bindings"
import { api, atom, done, fresh, literal, UNDEFINED, type Element, type Outcome, type RunState, type Runtime, type Value } from "./model"
import { calc } from "./values"

// Registration names in React DOM 19. A custom element can additionally
// receive native events through its own on* attributes.
const simple = [
  "Abort AuxClick BeforeToggle Cancel CanPlay CanPlayThrough Click Close ContextMenu Copy Cut",
  "Drag DragEnd DragEnter DragExit DragLeave DragOver DragStart Drop DurationChange Emptied Encrypted Ended Error",
  "GotPointerCapture Input Invalid KeyDown KeyPress KeyUp Load LoadedData LoadedMetadata LoadStart LostPointerCapture",
  "MouseDown MouseMove MouseOut MouseOver MouseUp Paste Pause Play Playing PointerCancel PointerDown PointerMove",
  "PointerOut PointerOver PointerUp Progress RateChange Reset Resize Seeked Seeking Stalled Submit Suspend TimeUpdate",
  "TouchCancel TouchEnd TouchStart VolumeChange Scroll Toggle TouchMove Waiting Wheel ScrollEnd",
  "AnimationEnd AnimationIteration AnimationStart DoubleClick Focus Blur TransitionRun TransitionStart TransitionCancel TransitionEnd",
  "Change Select BeforeInput CompositionEnd CompositionStart CompositionUpdate",
]
  .join(" ")
  .split(" ")
const eventNames = new Map<string, string>()
for (const name of simple) {
  const native = name === "DoubleClick" ? "dblclick" : name.toLowerCase()
  eventNames.set("on" + name, native)
  eventNames.set("on" + name + "Capture", native)
}
for (const name of ["MouseEnter", "MouseLeave", "PointerEnter", "PointerLeave"]) eventNames.set("on" + name, name.toLowerCase())
const disabledEvents = new Set(["click", "dblclick", "mousedown", "mousemove", "mouseup", "mouseenter"])
const controls = new Set(["button", "input", "select", "textarea"])

export const typeFor = (el: Element, key: string) => {
  if (!key.startsWith("on") || key.length === 2) return undefined
  const standard = eventNames.get(key)
  if (standard) return standard
  if (el.tag.includes("-")) return key.slice(2).replace(/Capture$/, "")
  return undefined
}

export const isHostEventName = (key: string) => eventNames.has(key)
export const registeredEvent = (el: Element, key: string) => typeFor(el, key) !== undefined

export interface EventHost {
  readonly element: Element
  readonly id: string
  readonly rt: Runtime
}

const tagName = (el: Element) => (el.type?.kind === "literal" && typeof el.type.value === "string" ? el.type.value : el.tag)
export const disabledFor = (el: Element, type: string) => (controls.has(tagName(el)) && disabledEvents.has(type) ? el.props.get("disabled") : undefined)
export const EVENT_TARGET = "@@screenproof/event-target"
const targetAddress = (id: string) => heapKey(id, EVENT_TARGET)
export const hostBinding = (state: RunState, id: string) => state.heap.get(targetAddress(id))
export const clearHostBinding = (state: RunState, id: string) => state.heap.delete(targetAddress(id))
export const bindHostTarget = (s: RunState, id: string, value: Value) => s.heap.set(targetAddress(id), value)

// All listeners on a native event receive the same target. React assigns
// currentTarget to each listener's own host and clears it before returning.
export const hostTarget = (s: RunState, host: EventHost): Value => {
  const el = host.element,
    tag = tagName(el)
  const old = s.heap.get(targetAddress(host.id))
  const receiver = old?.kind === "heap" ? old : { ...heapAlloc(s, "object"), intrinsic: "HostElement" as const }
  bindHostTarget(s, host.id, receiver)
  if (!old) {
    s.heap.set(heapKey(receiver.id, "nodeType"), literal(1))
    s.heap.set(heapKey(receiver.id, "blur"), api("host:dom-blur"))
    s.heap.set(heapKey(receiver.id, "focus"), api("host:dom-focus"))
  }
  s.heap.set(heapKey(receiver.id, "tagName"), literal(tag.toUpperCase()))
  for (const name of ["id", "className"]) {
    const raw = el.props.get(name)
    if (!raw || (raw.kind === "literal" && (raw.value == null || typeof raw.value === "boolean"))) s.heap.set(heapKey(receiver.id, name), literal(""))
    else if (raw.kind === "literal" || (raw.kind === "atom" && raw.type === "string")) s.heap.set(heapKey(receiver.id, name), calc("string", raw))
  }
  if (controls.has(tag)) {
    const disabled = el.props.get("disabled")
    s.heap.set(heapKey(receiver.id, "disabled"), disabled ? calc("truth", disabled) : literal(false))
    const kind = el.props.get("type")
    const checkable = tag === "input" && kind?.kind === "literal" && (kind.value === "checkbox" || kind.value === "radio")
    const initial = el.props.get("value") ?? el.props.get("defaultValue")
    const stable = checkable || tag === "button"
    const value = stable ? (initial ? calc("string", initial) : literal(checkable ? "on" : "")) : atom(fresh(s, "input"), tag + ".value", "input", "string")
    s.heap.set(heapKey(receiver.id, "value"), value)
    if (tag === "input") s.heap.set(heapKey(receiver.id, "checked"), atom(fresh(s, "checked"), "input.checked", "input", "boolean"))
  }
  return receiver
}

type Event = Extract<Value, { kind: "heap" }>
const methods = ["preventDefault", "isDefaultPrevented", "stopPropagation", "isPropagationStopped", "persist"]
export const syntheticEvent = (state: RunState, type: string, target: Value, phase: number, prevented: Value): Event => {
  const event: Event = {
    ...heapAlloc(state, "object", [
      ["type", literal(type)],
      ["eventPhase", literal(phase)],
      ["target", target],
      ["currentTarget", literal(null)],
      ["defaultPrevented", prevented],
      ["@stopped", literal(false)],
    ]),
    intrinsic: "SyntheticEvent",
  }
  for (const method of methods) state.heap.set(heapKey(event.id, method), api("event:" + method, event))
  return event
}
export const eventField = (state: RunState, event: Event, key: string) => state.heap.get(heapKey(event.id, key)) ?? UNDEFINED
export const eventMethod = (state: RunState, fn: Extract<Value, { kind: "api" }>): readonly Outcome<Value>[] | undefined => {
  const event = fn.receiver
  if (event?.kind !== "heap" || event.intrinsic !== "SyntheticEvent") return
  if (fn.name === "event:isPropagationStopped") return done(state, eventField(state, event, "@stopped"))
  if (fn.name === "event:isDefaultPrevented") return done(state, eventField(state, event, "defaultPrevented"))
  if (fn.name === "event:stopPropagation") state.heap.set(heapKey(event.id, "@stopped"), literal(true))
  if (fn.name === "event:preventDefault") state.heap.set(heapKey(event.id, "defaultPrevented"), literal(true))
  return done(state, UNDEFINED)
}
