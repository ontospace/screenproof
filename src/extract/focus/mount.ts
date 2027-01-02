import { forEachAsync } from "../../lang/ts/async"
import { FOCUS_BODY } from "../../check/focus/lifecycle"
import { callHandler, requestChange } from "./events"
import { assignRef, mergeRefs, singleChild, slot } from "./slots"
import { libraryPart, type FocusLibraryPart } from "./libraries"
import {
  checked,
  FocusUnsupported,
  is,
  isArray,
  native,
  record,
  scalar,
  siteOf,
  truth,
  type ElementValue,
  type HostNode,
  type Overlay,
  type Runtime,
  type Value,
  type Values,
} from "./runtime"

interface Compound {
  readonly driver: "radix" | "alert"
  readonly id: string
  readonly props: Values
  readonly active: boolean
  readonly mode: Overlay["mode"]
  readonly triggers: string[]
  contents: string[]
}
interface Parent {
  readonly physical?: string
  readonly logical?: string
  readonly overlay?: string
  readonly compound?: Compound
  readonly form?: string
  readonly native: boolean
  readonly fieldsetDisabled?: boolean
  readonly detailsHidden?: boolean
  readonly invisible?: boolean
}

const BUTTON_TAGS = new Set(["button", "input", "select", "textarea", "summary"])
const INPUT_ACTIONS = new Set(["button", "submit", "reset", "image", "checkbox", "radio", "file"])
const NATIVE_ACTIONS = new Set(["Button", "Pressable", "TouchableOpacity", "TouchableHighlight", "TouchableWithoutFeedback", "TouchableNativeFeedback", "Switch"])
const NATIVE_HOSTS = new Set(["View", "Text", "SafeAreaView", "TextInput", "ScrollView", "Image", "KeyboardAvoidingView", "ActivityIndicator", ...NATIVE_ACTIONS])

const elAttr = (part: ElementValue, key: string): Value => part.attrs.get(key)
const booleanAttr = (attrs: Values, key: string, item: ElementValue): boolean => truth(attrs.get(key), item.at)
const asString = (value: Value, item: ElementValue): string | undefined => {
  const input = scalar(value, item.at)
  return input == null ? undefined : String(input)
}
const tagRef = (item: ElementValue): Value => item.attrs.get("ref")

const tabIndex = (item: ElementValue): number | undefined => {
  const value = scalar(elAttr(item, "tabIndex") ?? elAttr(item, "tabindex"), item.at)
  if (value == null) return undefined
  // HTML parses a signed integer prefix and falls back to the default on invalid values.
  const parsed = /^\s*([+-]?\d+)/.exec(String(value))
  const number = parsed ? Number(parsed[1]) : undefined
  return number !== undefined && Number.isInteger(number) && number >= -2147483648 && number <= 2147483647 ? number : undefined
}
const hasHref = (item: ElementValue): boolean => {
  const value = scalar(elAttr(item, "href"), item.at)
  return typeof value === "string" || typeof value === "number"
}
const htmlItem = (item: ElementValue, tag: string, type: string): boolean =>
  BUTTON_TAGS.has(tag) ||
  ((tag === "a" || tag === "area") && hasHref(item)) ||
  ((tag === "audio" || tag === "video") && booleanAttr(item.attrs, "controls", item)) ||
  elAttr(item, "contentEditable") === true ||
  elAttr(item, "contentEditable") === "true" ||
  elAttr(item, "contentEditable") === "" ||
  elAttr(item, "contentEditable") === "plaintext-only" ||
  (tag === "iframe" && type !== "hidden")

const authoredStyle = (item: ElementValue): { readonly hidden: boolean; readonly invisible: boolean | undefined } => {
  const style = checked(elAttr(item, "style"), item.at)
  if (style === undefined || style === null || !is(style, "record")) return { hidden: false, invisible: undefined }
  const display = scalar(style.fields.get("display"), item.at)
  const visibility = scalar(style.fields.get("visibility"), item.at)
  return {
    hidden: display === "none" || scalar(style.fields.get("contentVisibility"), item.at) === "hidden",
    invisible: visibility === "visible" ? false : visibility === "hidden" || visibility === "collapse" ? true : undefined,
  }
}

const hostNode = (rt: Runtime, item: ElementValue, id: string, tag: string, parent: Parent, role?: HostNode["role"]): HostNode => {
  const native = parent.native
  const type = asString(elAttr(item, "type"), item)?.toLowerCase() ?? (tag === "button" ? "submit" : "")
  const style = authoredStyle(item)
  const disabledByAttr = (native || new Set(["button", "input", "select", "textarea", "fieldset", "option", "optgroup"]).has(tag)) && booleanAttr(item.attrs, "disabled", item)
  const disabled = disabledByAttr || (parent.fieldsetDisabled === true && BUTTON_TAGS.has(tag) && tag !== "summary")
  const hidden = parent.detailsHidden === true || style.hidden || booleanAttr(item.attrs, "hidden", item) || (tag === "input" && type === "hidden")
  const intrinsic = native ? NATIVE_ACTIONS.has(tag) || tag === "TextInput" || (tag === "View" && booleanAttr(item.attrs, "focusable", item)) : htmlItem(item, tag, type)
  const index = native ? undefined : (tabIndex(item) ?? (intrinsic ? 0 : undefined))
  const focusable = !disabled && !hidden && (native ? intrinsic : index !== undefined || tag === "dialog" || role === "dialog-root")
  const activatable =
    !disabled &&
    !hidden &&
    (native
      ? NATIVE_ACTIONS.has(tag) || item.attrs.has("onPress")
      : (role !== undefined && role !== "dialog-root") || tag === "button" || tag === "summary" || (tag === "input" && INPUT_ACTIONS.has(type)) || (tag === "a" && intrinsic))
  const names = [elAttr(item, "id"), elAttr(item, "aria-label"), elAttr(item, "accessibilityLabel"), elAttr(item, "testID")]
  const label = names.find((name): name is string => typeof name === "string" && name.length > 0) ?? `${tag}@${siteOf(item.at).line}`
  const node: HostNode = {
    id,
    at: item.at,
    tag,
    label,
    parent: parent.physical,
    eventParent: parent.logical,
    attrs: item.attrs,
    overlay: parent.overlay,
    family: native ? "native" : "dom",
    role,
    disabled,
    hidden,
    invisible: style.invisible ?? parent.invisible ?? false,
    inert: booleanAttr(item.attrs, "inert", item),
    tabIndex: index,
    focusable,
    activatable,
    form: parent.form,
  }
  rt.view.hosts.set(id, node)
  assignRef(rt, tagRef(item), id, item.at)
  return node
}

const childKey = (value: Value, index: number): string => {
  if (!is(value, "element")) return String(index)
  const key = value.attrs.get("key")
  if (key === undefined || key === null) return String(index)
  return `key(${encodeURIComponent(String(scalar(key, value.at)))})`
}
const mountChildren = async (rt: Runtime, list: readonly Value[], parent: Parent, id: string): Promise<void> => {
  const keys = new Set<string>()
  await forEachAsync(list, async (child, index) => {
    const key = childKey(child, index)
    if (keys.has(key)) throw new FocusUnsupported(is(child, "element") ? child.at : undefined, "Several siblings use the same React key on a focus path.")
    keys.add(key)
    await mount(rt, child, parent, `${id}/${key}`)
  })
}

const mountHost = async (rt: Runtime, item: ElementValue, tag: string, parent: Parent, address: string, role?: HostNode["role"]): Promise<HostNode> => {
  const id = `${address}:${tag}`
  const node = hostNode(rt, item, id, tag, parent, role)
  const childParent: Parent = {
    ...parent,
    physical: id,
    logical: id,
    form: tag === "form" ? id : parent.form,
    invisible: node.invisible,
    fieldsetDisabled: parent.fieldsetDisabled || (tag === "fieldset" && node.disabled),
  }
  const hasSpecialChildren = tag === "fieldset" || tag === "details"
  if (hasSpecialChildren) {
    let firstExemption = true
    const detailsClosed = tag === "details" && !booleanAttr(item.attrs, "open", item)
    await forEachAsync(item.children, async (child, index) => {
      const exempt = firstExemption && is(child, "element") && (tag === "fieldset" ? child.tag === "legend" : child.tag === "summary")
      if (exempt) firstExemption = false
      await mount(
        rt,
        child,
        {
          ...childParent,
          fieldsetDisabled: exempt && tag === "fieldset" ? parent.fieldsetDisabled : childParent.fieldsetDisabled,
          detailsHidden: parent.detailsHidden || (detailsClosed && !exempt),
        },
        `${id}/${childKey(child, index)}`
      )
    })
  } else await mountChildren(rt, item.children, childParent, id)
  if (item.attrs.has("dangerouslySetInnerHTML")) rt.view.opaque.push({ at: item.at, reason: "Raw HTML can add unmodeled focus controls or events.", overlay: parent.overlay })
  return node
}

const webOverlay = async (rt: Runtime, item: ElementValue, tag: string, parent: Parent, address: string): Promise<boolean> => {
  const role = checked(elAttr(item, "role"), item.at)
  const modal = checked(elAttr(item, "aria-modal"), item.at)
  if (tag !== "dialog" && role !== "dialog" && role !== "alertdialog" && modal !== true && modal !== "true") return false
  const id = `${address}:${tag}`
  const driver = tag === "dialog" ? "html" : "aria"
  const mode = modal === "true" || modal === true ? "modal" : "nonmodal"
  const active = driver === "html" ? booleanAttr(item.attrs, "open", item) : true
  rt.view.overlays.set(id, { id, parent: parent.overlay, mode, driver, active, attrs: item.attrs, site: siteOf(item.at), root: id })
  await mountHost(rt, item, tag, { ...parent, overlay: id }, address)
  return true
}

const overlayHost = async (
  rt: Runtime,
  item: ElementValue,
  attrs: Values,
  overlay: Overlay,
  tag: string,
  parent: Parent,
  address: string,
  role?: HostNode["role"]
): Promise<void> => {
  rt.view.overlays.set(overlay.id, overlay)
  if (overlay.active) await mountHost(rt, { ...item, attrs }, tag, { ...parent, overlay: overlay.id, native: overlay.driver === "native" }, address, role)
}

const controlled = (item: ElementValue, key: string): boolean | undefined => {
  const value = checked(elAttr(item, key), item.at)
  if (value === undefined) return undefined
  if (typeof value === "boolean") return value
  throw new FocusUnsupported(item.at, `The '${key}' value does not have a known Boolean dialog meaning.`)
}

const mountSlot = async (rt: Runtime, item: ElementValue, attrs: Values, parent: Parent, address: string): Promise<void> => {
  await mount(rt, slot(singleChild(item), attrs), parent, address)
}

const composeAction = async (rt: Runtime, item: ElementValue, compound: Compound, part: string, address: string, parent: Parent): Promise<void> => {
  const role = part === "Trigger" ? "trigger" : "close"
  const args = new Map<string, Value>([["type", "button"], ...item.attrs])
  if (controlled(item, "asChild") !== true) {
    const node = await mountHost(rt, { ...item, attrs: args }, "button", parent, address, role)
    rt.view.hosts.set(node.id, { ...node, compound: compound.id, rolePart: part })
    if (role === "trigger") compound.triggers.push(node.id)
    return
  }
  const source = item.attrs.get("onClick")
  args.delete("asChild")
  args.set(
    "onClick",
    native(
      async ([event], at, caller) => {
        await callHandler(caller, source, [event], at)
        if (is(event, "event") && !event.prevented) await requestChange(caller, compound.id, role === "trigger" ? !caller.view.compounds.get(compound.id)?.active : false, at)
        return undefined
      },
      `dialog-slot:${compound.id}:${role}`,
      [source]
    )
  )
  const slotRef = `${address}:dialog-slot-ref`
  if (role === "trigger" || part === "Cancel") args.set("ref", mergeRefs(item.attrs.get("ref"), { kind: "ref", id: slotRef }))
  await mountSlot(rt, item, args, parent, address)
  const target = rt.view.bindings.get(slotRef)
  const node = target && rt.view.hosts.get(target)
  if (node && role === "trigger") compound.triggers.push(node.id)
  if (node && part === "Cancel") rt.view.hosts.set(node.id, { ...node, rolePart: part })
}

const radixPart = async (rt: Runtime, item: ElementValue, part: FocusLibraryPart, parent: Parent, address: string): Promise<void> => {
  if (part.part === "Root") {
    const id = `${address}:${part.family}`
    const value = controlled(item, "open")
    const binding = value === undefined ? `${id}:radix-open` : undefined
    if (binding && !rt.state.hooks.has(binding)) rt.state.hooks.set(binding, controlled(item, "defaultOpen") ?? false)
    const compound: Compound = {
      id,
      driver: part.family === "alert" ? "alert" : "radix",
      props: item.attrs,
      active: value ?? rt.state.hooks.get(binding!) === true,
      mode: part.family === "alert" || (controlled(item, "modal") ?? true) ? "modal" : "nonmodal",
      contents: [],
      triggers: [],
    }
    rt.view.compounds.set(id, { active: compound.active, binding, onChange: item.attrs.get("onOpenChange") })
    await mountChildren(rt, item.children, { ...parent, compound }, id)
    rt.view.finalize.push(() => {
      for (const content of compound.contents) {
        const overlay = rt.view.overlays.get(content)
        if (overlay) rt.view.overlays.set(content, { ...overlay, trigger: compound.triggers.at(-1) })
      }
      if (compound.contents.length > 1) rt.view.opaque.push({ at: item.at, reason: "One dialog root controls multiple content scopes.", overlay: parent.overlay })
    })
    return
  }
  const compound = parent.compound
  if (!compound) throw new FocusUnsupported(item.at, "This Radix dialog part has no corresponding reachable Root.")
  if (part.part === "Portal") {
    if (elAttr(item, "container") != null || controlled(item, "forceMount") === true) throw new FocusUnsupported(item.at, "The Radix portal uses a custom target or forceMount.")
    // Radix portals are mounted in the document; React events still bubble to their logical parent.
    if (compound.active) rt.view.portals.push(async () => await mountChildren(rt, item.children, { ...parent, physical: undefined }, `${address}:portal`))
    return
  }
  if (part.part === "Content") {
    if (controlled(item, "forceMount") === true) throw new FocusUnsupported(item.at, "Radix Content forceMount depends on its closed-state CSS and transitions.")
    const substituted = controlled(item, "asChild") === true
    const id = `${address}:radix-content`
    const props = new Map<string, Value>([["tabIndex", -1], ...item.attrs])
    props.delete("asChild")
    const root = `${address}:div`
    const overlay: Overlay = {
      id,
      site: siteOf(item.at),
      root,
      parent: parent.overlay,
      driver: compound.driver,
      mode: compound.mode,
      attrs: item.attrs,
      active: compound.active,
      compound: compound.id,
      onChange: compound.props.get("onOpenChange"),
    }
    compound.contents.push(id)
    if (!substituted) await overlayHost(rt, item, props, overlay, "div", parent, address, "dialog-root")
    else {
      rt.view.overlays.set(id, overlay)
      if (!compound.active) return
      const ref = `${address}:content-ref`
      props.set("ref", mergeRefs(props.get("ref"), { kind: "ref", id: ref }))
      await mountSlot(rt, item, props, { ...parent, overlay: id }, address)
      const actual = rt.view.bindings.get(ref)
      if (!actual) throw new FocusUnsupported(item.at, "The substituted Radix Content does not expose a host ref.")
      rt.view.overlays.set(id, { ...overlay, root: actual })
    }
    return
  }
  if (part.part === "Trigger" || part.part === "Close" || part.part === "Cancel" || part.part === "Action") {
    await composeAction(rt, item, compound, part.part, address, parent)
    return
  }
  if (part.part === "Overlay" && !compound.active) return
  if (part.part === "Overlay" || part.part === "Title" || part.part === "Description") {
    const tag = part.part === "Title" ? "h2" : part.part === "Description" ? "p" : "div"
    if (controlled(item, "asChild") === true) await mountSlot(rt, item, item.attrs, parent, address)
    else await mountHost(rt, item, tag, parent, address)
    return
  }
  if (part.part === "Positioner") {
    await mountChildren(rt, item.children, parent, `${address}:positioner`)
    return
  }
  throw new FocusUnsupported(item.at, `Radix '${part.part}' is outside the supported focus parts.`)
}

const headlessPart = async (rt: Runtime, item: ElementValue, part: FocusLibraryPart, parent: Parent, address: string): Promise<void> => {
  if (part.part === "Root") {
    if (controlled(item, "static") === true || controlled(item, "unmount") === false || controlled(item, "transition") === true)
      throw new FocusUnsupported(item.at, "The Headless UI dialog has a custom mount or transition policy.")
    const tag = asString(elAttr(item, "as"), item) ?? "div"
    const root = `${address}:${tag}`
    const open = controlled(item, "open")
    if (open === undefined) throw new FocusUnsupported(item.at, "Headless UI dialog open state is inherited from an unmodeled provider.")
    const overlay: Overlay = {
      id: root,
      site: siteOf(item.at),
      parent: parent.overlay,
      root,
      mode: "modal",
      driver: "headless",
      active: open,
      attrs: item.attrs,
      onChange: elAttr(item, "onClose"),
    }
    await overlayHost(rt, item, item.attrs, overlay, tag, { ...parent, physical: undefined }, address, "dialog-root")
    return
  }
  const tag = asString(elAttr(item, "as"), item) ?? (part.part === "DialogTitle" ? "h2" : part.part === "Description" ? "p" : part.part === "Close" ? "button" : "div")
  const control = part.part === "Close" ? { ...item, attrs: new Map<string, Value>([["type", "button"], ...item.attrs]) } : item
  await mountHost(rt, control, tag, parent, address, part.part === "Close" ? "close" : undefined)
}

const nativePart = async (rt: Runtime, item: ElementValue, part: FocusLibraryPart, parent: Parent, address: string): Promise<void> => {
  if (part.part === "Modal") {
    const root = `${address}:Modal`
    const overlay: Overlay = {
      id: root,
      site: siteOf(item.at),
      parent: parent.overlay,
      root,
      mode: "native",
      driver: "native",
      active: controlled(item, "visible") ?? true,
      attrs: item.attrs,
      onChange: elAttr(item, "onRequestClose"),
    }
    await overlayHost(rt, item, item.attrs, overlay, "Modal", parent, address)
  } else if (NATIVE_HOSTS.has(part.part)) await mountHost(rt, item, part.part, { ...parent, native: true }, address)
  else rt.view.opaque.push({ at: item.at, reason: `React Native '${part.part}' may add native focus targets or events.`, overlay: parent.overlay })
}

const mount = async (rt: Runtime, value: Value, parent: Parent, address: string): Promise<void> => {
  rt.budget.tick()
  if (isArray(value)) {
    await mountChildren(rt, value, parent, address)
    return
  }
  if (is(value, "record") && value.fields.has("$focusPortal")) {
    const target = value.fields.get("$focusPortal")
    if (!is(target, "host") || target.id !== FOCUS_BODY) throw new FocusUnsupported(undefined, "Only a portal into document.body has a modeled focus order.")
    if (parent.overlay && ["radix", "alert", "headless"].includes(rt.view.overlays.get(parent.overlay)?.driver ?? "")) {
      throw new FocusUnsupported(undefined, "A raw React portal in a managed dialog does not establish membership in its focus scope.")
    }
    rt.view.portals.push(async () => await mount(rt, value.fields.get("children"), { ...parent, physical: undefined }, `${address}:portal`))
    return
  }
  if (is(value, "unknown")) {
    if (value.textOnly) return
    throw new FocusUnsupported(undefined, value.reason)
  }
  if (!is(value, "element")) return
  const tag = value.tag
  if (typeof tag === "string") {
    if (!(await webOverlay(rt, value, tag, parent, address))) await mountHost(rt, value, tag, parent, address)
    return
  }
  if (is(tag, "closure")) {
    const instance = `${address}:component(${siteOf(tag.fn).id})`
    rt.view.instances.add(instance)
    const props = new Map(value.attrs)
    props.delete("key")
    if (tag.forwardRef) props.delete("ref")
    const rendered = await rt.call(tag, [record(props), ...(tag.forwardRef ? [tagRef(value)] : [])], value.at, instance)
    await mount(rt, rendered, parent, instance)
    return
  }
  const part = is(tag, "package") ? libraryPart(tag) : undefined
  if (!part) {
    rt.view.opaque.push({ at: value.at, reason: `Cannot resolve the rendered component '${value.at.tagName.getText()}' to a focus model.`, overlay: parent.overlay })
    // An opaque wrapper cannot establish reachability of its children.
    return
  }
  switch (part.family) {
    case "react":
      await mountChildren(rt, value.children, parent, `${address}:fragment`)
      break
    case "icon":
      await mountHost(rt, { ...value, children: [] }, "svg", parent, address)
      break
    case "popover":
      // Non-modal popovers do not trap focus or demand a modal return target.
      await mountChildren(rt, value.children, parent, `${address}:popover`)
      break
    case "radix":
    case "alert":
      await radixPart(rt, value, part, parent, address)
      break
    case "headless":
      await headlessPart(rt, value, part, parent, address)
      break
    case "native":
      await nativePart(rt, value, part, parent, address)
      break
  }
}

export const mountFocusTree = async (rt: Runtime, value: Value): Promise<void> => {
  await mount(rt, value, { native: false }, "root")
  for (const portal of rt.view.portals) await portal()
  for (const finalize of rt.view.finalize) finalize()
}
