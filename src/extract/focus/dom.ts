import { parse as parseCss, type CssNode, type Selector, type SelectorList } from "css-tree"
import type { Node } from "../../lang/ts"
import { FOCUS_BODY, FOCUS_BROWSER } from "../../check/focus/lifecycle"
import {
  checked,
  FocusUnsupported,
  host,
  is,
  native,
  record,
  scalar,
  truth,
  unknown,
  type HostNode,
  type Overlay,
  type PackageValue,
  type Runtime,
  type Store,
  type Value,
  type View,
} from "./runtime"

export const DOCUMENT = "@document"
export const WINDOW = "@window"

export const ancestry = (view: View, id: string): HostNode[] => {
  const nodes: HostNode[] = []
  const seen = new Set<string>()
  let cur = view.hosts.get(id)
  while (cur && !seen.has(cur.id)) {
    nodes.push(cur)
    seen.add(cur.id)
    cur = cur.parent === undefined ? undefined : view.hosts.get(cur.parent)
  }
  return nodes
}

export const isInside = (view: View, id: string, overlay: string): boolean => {
  const scope = view.overlays.get(overlay)
  if (scope?.driver === "html" || scope?.driver === "aria") return ancestry(view, id).some((node) => node.id === scope.root)
  let parent = view.hosts.get(id)?.overlay
  while (parent !== undefined) {
    if (parent === overlay) return true
    parent = view.overlays.get(parent)?.parent
  }
  return false
}

export const active = (view: View, state: Store, overlay: Overlay): boolean => {
  if (!(overlay.driver === "html" ? !state.closedDialogs.has(overlay.id) && (state.dialogs.has(overlay.id) || overlay.active) : overlay.active)) return false
  const path = ancestry(view, overlay.root)
  if (path.some((node) => node.hidden) || (overlay.driver === "html" && state.dialogs.get(overlay.id)?.mode === "modal" ? path[0]?.inert : path.some((node) => node.inert)))
    return false
  if (overlay.parent === undefined) return true
  const parent = view.overlays.get(overlay.parent)
  return parent !== undefined && active(view, state, parent)
}

export const topModal = (view: View, state: Store): Overlay | undefined => {
  for (let i = state.activation.length - 1; i >= 0; i--) {
    const item = view.overlays.get(state.activation[i]!)
    if (!item || !active(view, state, item)) continue
    if (item.driver === "html" ? state.dialogs.get(item.id)?.mode === "modal" : item.mode === "modal" || item.mode === "native") return item
  }
  return undefined
}

export const browserBoundary = (view: View, state: Store): Overlay | undefined => {
  for (let i = state.activation.length - 1; i >= 0; i--) {
    const item = view.overlays.get(state.activation[i]!)
    if (!item || !active(view, state, item)) continue
    if (item.driver === "radix" || item.driver === "alert" || item.driver === "headless") {
      if (item.mode === "modal") return item
    }
    if (item.driver === "html" && state.dialogs.get(item.id)?.mode === "modal") return item
    if (item.driver === "native") return item
  }
  return undefined
}

export const reachableHost = (view: View, state: Store, item: HostNode): boolean => {
  const path = ancestry(view, item.id)
  const html = state.activation.findLast((id) => state.dialogs.get(id)?.mode === "modal" && view.overlays.get(id)?.driver === "html")
  const boundaryIndex = html === undefined ? -1 : path.findIndex((node) => node.id === html)
  if (html !== undefined && item.family === "dom" && boundaryIndex === -1) return false
  if (item.invisible || path.some((node) => node.hidden) || (boundaryIndex === -1 ? path : path.slice(0, boundaryIndex + 1)).some((node) => node.inert)) return false
  let scope = item.overlay
  while (scope !== undefined) {
    const dialog = view.overlays.get(scope)
    if (!dialog || !active(view, state, dialog)) return false
    scope = dialog.parent
  }
  const boundary = browserBoundary(view, state)
  return boundary === undefined || isInside(view, item.id, boundary.id)
}

const canTab = (view: View, state: Store, node: HostNode): boolean =>
  node.family === "dom" && node.focusable && node.tabIndex !== undefined && node.tabIndex >= 0 && reachableHost(view, state, node)

export const inputType = (node: HostNode): string => String(scalar(node.attrs.get("type"), node.at) ?? (node.tag === "button" ? "submit" : "text")).toLowerCase()

export const radioGroup = (node: HostNode): string | undefined => {
  if (node.tag !== "input" || inputType(node) !== "radio") return undefined
  const name = scalar(node.attrs.get("name"), node.at)
  return typeof name === "string" && name !== "" ? JSON.stringify([node.attrs.get("form") ?? node.form, name]) : undefined
}

export const isChecked = (view: View, state: Store, node: HostNode): boolean => {
  if (state.checked.has(node.id)) return state.checked.get(node.id) === true
  const group = radioGroup(node)
  if (group !== undefined) {
    // Setting a later checked radio in a group clears an earlier one in the connected document.
    const selected = [...view.hosts.values()].findLast(
      (item) => radioGroup(item) === group && (state.checked.get(item.id) ?? truth(item.attrs.get("checked") ?? item.attrs.get("defaultChecked"), item.at))
    )
    return selected?.id === node.id
  }
  return truth(node.attrs.get("checked") ?? node.attrs.get("defaultChecked"), node.at)
}

export const tabOrder = (view: View, state: Store, reverse = false): HostNode[] => {
  const order = [...view.hosts.values()].filter((node) => canTab(view, state, node))
  const sortKey = (node: HostNode): number => (node.tabIndex === 0 ? Number.POSITIVE_INFINITY : (node.tabIndex ?? Number.POSITIVE_INFINITY))
  order.sort((left, right) => sortKey(left) - sortKey(right))
  const groups = new Map<string, HostNode[]>()
  for (const node of order) {
    const group = radioGroup(node)
    if (!group) continue
    const prior = groups.get(group) ?? []
    prior.push(node)
    groups.set(group, prior)
  }
  return order.filter((node) => {
    const group = radioGroup(node)
    if (!group) return true
    const options = groups.get(group) ?? []
    const selected = options.find((item) => isChecked(view, state, item)) ?? (reverse ? options.at(-1) : options[0])
    return selected?.id === node.id
  })
}

const BOOLEAN_ATTRIBUTES = new Set(["disabled", "hidden", "inert", "controls", "open", "checked", "required", "readonly", "multiple", "novalidate", "formnovalidate"])
const REACT_NAMES = new Map([
  ["class", "className"],
  ["tabindex", "tabIndex"],
  ["readonly", "readOnly"],
  ["contenteditable", "contentEditable"],
  ["formnovalidate", "formNoValidate"],
  ["novalidate", "noValidate"],
  ["commandfor", "commandFor"],
  ["formmethod", "formMethod"],
])

const htmlAttribute = (rt: Runtime, node: HostNode, name: string, at: Node): string | null => {
  const key = name.toLowerCase()
  if (key === "open" && node.tag === "dialog") return !rt.state.closedDialogs.has(node.id) && (rt.state.dialogs.has(node.id) || truth(node.attrs.get("open"), at)) ? "" : null
  const value = scalar(node.attrs.get(REACT_NAMES.get(key) ?? key) ?? node.attrs.get(key) ?? (key === "checked" ? node.attrs.get("defaultChecked") : undefined), at)
  if (value == null) return null
  if (BOOLEAN_ATTRIBUTES.has(key)) return value ? "" : null
  if (typeof value === "boolean" && !key.startsWith("aria-") && !key.startsWith("data-") && key !== "contenteditable" && key !== "focusable") return null
  return String(value)
}

type SelectorTest = (rt: Runtime, node: HostNode) => boolean

const compileSelector = (selector: Selector, source: string, at: Node, allowNot = true): SelectorTest => {
  const children = selector.children.toArray()
  if (children.length === 0) throw new FocusUnsupported(at, "An empty selector branch cannot match focus controls.")
  const tests: SelectorTest[] = []
  for (const child of children) tests.push(compileSelectorNode(child, source, at, allowNot))
  return (rt, node) => tests.every((test) => test(rt, node))
}

const compileSelectorNode = (child: CssNode, source: string, at: Node, allowNot: boolean): SelectorTest => {
  switch (child.type) {
    case "TypeSelector": {
      const tag = child.name.toLowerCase()
      return tag === "*" ? () => true : (_, node) => node.tag === tag
    }
    case "IdSelector": {
      const id = child.name
      return (rt, node) => htmlAttribute(rt, node, "id", at) === id
    }
    case "ClassSelector": {
      const cls = child.name
      return (rt, node) => (htmlAttribute(rt, node, "class", at) ?? "").split(/\s+/).includes(cls)
    }
    case "AttributeSelector": {
      if (child.flags !== null || (child.matcher !== null && child.matcher !== "=")) {
        throw new FocusUnsupported(at, `Cannot evaluate selector '${source}' in the focus model.`)
      }
      const name = child.name.name
      const expected = child.value === null ? undefined : child.value.type === "String" ? child.value.value : child.value.name
      return (rt, node) => {
        const value = htmlAttribute(rt, node, name, at)
        return value !== null && (expected === undefined || value === expected)
      }
    }
    case "PseudoClassSelector": {
      if (child.name === "disabled" && child.children === null) return (_, node) => node.disabled
      if (child.name === "focus" && child.children === null) return (rt, node) => rt.state.focus === node.id
      if (child.name === "not" && allowNot && child.children !== null) {
        const args = child.children.toArray()
        const list = args.length === 1 && args[0]?.type === "SelectorList" ? (args[0] as SelectorList).children.toArray() : undefined
        if (list === undefined || list.length !== 1 || list[0]?.type !== "Selector") {
          throw new FocusUnsupported(at, `Cannot evaluate selector '${source}' in the focus model.`)
        }
        const excluded = compileSelector(list[0], source, at, false)
        return (rt, node) => !excluded(rt, node)
      }
      throw new FocusUnsupported(at, `Cannot evaluate selector '${source}' in the focus model.`)
    }
    default:
      throw new FocusUnsupported(at, `Cannot evaluate selector '${source}' in the focus model.`)
  }
}

const selectors = (value: Value, at: Node): SelectorTest[] => {
  const source = scalar(value, at)
  if (typeof source !== "string" || !source.trim()) throw new FocusUnsupported(at, "Cannot determine the DOM focus selector.")
  if (source.includes("\\")) throw new FocusUnsupported(at, "Escaped selector tokens are outside the focus model.")
  let ast: CssNode
  try {
    ast = parseCss(source, { context: "selectorList", parseAtrulePrelude: false, parseValue: false })
  } catch {
    throw new FocusUnsupported(at, "Invalid DOM selector on this focus path.")
  }
  if (ast.type !== "SelectorList") throw new FocusUnsupported(at, "Invalid DOM selector on this focus path.")
  return ast.children.toArray().map((branch) => {
    if (branch.type !== "Selector") throw new FocusUnsupported(at, "Invalid DOM selector on this focus path.")
    return compileSelector(branch, source, at)
  })
}

const domQuery = (rt: Runtime, root: string, query: Value, callAt: Node): HostNode[] => {
  if (rt.phase === "render") throw new FocusUnsupported(callAt, "A DOM query during render can depend on the previous commit.")
  const terms = selectors(query, callAt)
  return [...rt.view.hosts.values()].filter(
    (node) =>
      node.family === "dom" &&
      node.id !== root &&
      (root === DOCUMENT ||
        root === FOCUS_BODY ||
        ancestry(rt.view, node.id)
          .slice(1)
          .some((parent) => parent.id === root)) &&
      terms.some((matches) => matches(rt, node))
  )
}

const listeners = (id: string, add: boolean): Value =>
  native(async ([event, callback, options], at, rt) => {
    const type = scalar(event, at)
    if (typeof type !== "string" || (!is(callback, "closure") && !is(callback, "call"))) throw new FocusUnsupported(at, "The DOM listener cannot be identified or invoked.")
    const capture = is(options, "record") ? truth(options.fields.get("capture"), at) : truth(options, at)
    if (is(options, "record") && [...options.fields.keys()].some((key) => key !== "capture"))
      throw new FocusUnsupported(at, "Listener once, passive, or signal behavior is outside the focus model.")
    await rt.listen({ target: id, event: type, callback, capture }, add, at)
    return undefined
  })

export const readDomMember = (rt: Runtime, id: string, key: string, at: Node): Value => {
  const item = rt.view.hosts.get(id)
  switch (key) {
    case "focus":
      return native(async (_, callAt, caller) => {
        if (item?.family === "native") throw new FocusUnsupported(callAt, "Native .focus() depends on the host platform.")
        await caller.focus(id)
        return undefined
      })
    case "blur":
      return native(async (_, callAt, caller) => {
        await caller.blur(id, callAt)
        return undefined
      })
    case "showModal":
    case "show":
      return native(async (_, callAt, caller) => {
        await caller.open(id, key === "showModal" ? "modal" : "nonmodal", callAt)
        return undefined
      })
    case "close":
    case "requestClose":
      return native(async (_, callAt, caller) => {
        await caller.close(id, key === "requestClose", callAt)
        return undefined
      })
    case "open":
      return item?.tag === "dialog" ? !rt.state.closedDialogs.has(id) && (rt.state.dialogs.has(id) || Boolean(item.attrs.get("open"))) : undefined
    case "activeElement":
      if (id !== DOCUMENT || rt.phase === "render") return unknown("The active DOM element is unavailable during render.")
      return host(rt.state.focus === FOCUS_BROWSER ? FOCUS_BODY : rt.state.focus)
    case "body":
      return id === DOCUMENT || id === WINDOW ? host(FOCUS_BODY) : undefined
    case "document":
      return id === WINDOW ? host(DOCUMENT) : undefined
    case "getElementById":
      return native(async ([requested], callAt, caller) => {
        if (id !== DOCUMENT || caller.phase === "render") throw new FocusUnsupported(callAt, "Cannot resolve getElementById on this path.")
        const domId = String(scalar(requested, callAt))
        const found = [...caller.view.hosts.values()].find((node) => node.family === "dom" && htmlAttribute(caller, node, "id", callAt) === domId)
        return found ? host(found.id) : null
      })
    case "querySelector":
    case "querySelectorAll":
      return native(async ([query], callAt, caller) => {
        const found = domQuery(caller, id, query, callAt)
        return key === "querySelector" ? (found[0] ? host(found[0].id) : null) : found.map((node) => host(node.id))
      })
    case "firstElementChild":
    case "lastElementChild": {
      const children = [...rt.view.hosts.values()].filter((node) => node.parent === id)
      const child = key === "firstElementChild" ? children[0] : children.at(-1)
      return child ? host(child.id) : null
    }
    case "contains":
      return native(async ([value], callAt, caller) => {
        checked(value, callAt)
        return is(value, "host") && (id === FOCUS_BODY || id === DOCUMENT || ancestry(caller.view, value.id).some((node) => node.id === id))
      })
    case "matches":
      return native(async ([query], callAt, caller) => !!item && selectors(query, callAt).some((matches) => matches(caller, item)))
    case "addEventListener":
      return listeners(id, true)
    case "removeEventListener":
      return listeners(id, false)
    case "id":
      return item ? (htmlAttribute(rt, item, "id", at) ?? "") : ""
    case "tagName":
      return item?.tag.toUpperCase()
    case "checked":
      return item?.tag === "input" ? isChecked(rt.view, rt.state, item) : undefined
    case "value":
      return item?.attrs.has("value") ? item.attrs.get("value") : unknown("The editable control value is not finite in this focus path.")
    case "disabled":
      return item?.disabled
    case "hidden":
      return item?.hidden
    case "tabIndex":
      return item?.tabIndex ?? -1
    case "isConnected":
      return item !== undefined || id === DOCUMENT || id === FOCUS_BODY || id === WINDOW
    case "dataset":
      return record(
        new Map(
          [...(item?.attrs ?? [])]
            .filter(([name]) => name.startsWith("data-"))
            .map(([name, value]) => [name.slice(5).replace(/-([a-z])/g, (_, c: string) => c.toUpperCase()), value])
        )
      )
    case "getAttribute":
      return native(async ([name], callAt, caller) => (item ? htmlAttribute(caller, item, String(scalar(name, callAt)), callAt) : null))
    case "hasAttribute":
      return native(async ([name], callAt, caller) => (item ? htmlAttribute(caller, item, String(scalar(name, callAt)), callAt) !== null : false))
    default:
      return unknown(`${at.getSourceFile().fileName} uses unsupported DOM property '${key}' in a focus path.`)
  }
}

export const readGlobal = (rt: Runtime, receiver: PackageValue, key: string, at: Node): Value => {
  const root = receiver.names.join(".")
  if (root === "document") return readDomMember(rt, DOCUMENT, key, at)
  if (root === "window" && key !== "queueMicrotask") return readDomMember(rt, WINDOW, key, at)
  return { ...receiver, names: [...receiver.names, key] }
}
