import { boxParts, mayBeValid } from "../../../lang/css/shorthand"
import { cssText, type CssToken } from "../../../extract/css/syntax"
import { cssWide, valueOf, invalid, unknown, type Reading } from "../../../extract/css/cascade"
import { describeMedia } from "../../../extract/css/media"
import { FOCUS, type DomNode, type DomSnapshot, type Incomplete, type Projection, Unsupported, label, relation, seq } from "./model"
import { viewportFixed } from "./layout"
import { type DomStyles, displayOf } from "./styles"

const nativeTags = new Set(["button", "iframe", "input", "select", "textarea", "summary"])
const formControl = new Set(["button", "input", "select", "textarea", "fieldset", "optgroup", "option"])
const hiddenTags = new Set(["head", "link", "meta", "script", "style", "template", "title"])
const isTrue = (value: string | undefined): boolean => value?.toLowerCase() === "true"

const flatParent = (state: DomSnapshot, node: DomNode): DomNode | undefined => {
  const parent = state.tree.get(node)?.parent
  if (parent === undefined) return undefined
  const projected = state.nodes.get(parent)
  return projected?.kind === "shadow" ? projected.host : projected
}

export const focusChain = (state: DomSnapshot, node: DomNode): DomNode[] => {
  const chain: DomNode[] = []
  for (let current: DomNode | undefined = node; current !== undefined && current.kind === "element"; current = flatParent(state, current)) {
    chain.push(current)
  }
  return chain
}

export interface FocusFacts {
  readonly native: boolean
  readonly explicit: boolean
  readonly disabled: boolean
  readonly rendered: boolean
  readonly inert: readonly DomNode[]
  readonly ariaHidden: readonly DomNode[]
  readonly outsideNativeModal: boolean
}

const tabindex = (value: string | undefined): boolean => {
  // HTML's signed integer parser reads a prefix and permits leading ASCII
  // whitespace. A negative tabindex is still programmatically focusable.
  const parsed = value?.match(/^[\t\n\f\r ]*[+-]?\d+/)?.[0]
  return parsed !== undefined && Number.isFinite(Number(parsed))
}

const visibility = (tokens: readonly CssToken[]): Reading<string> => {
  const key = cssText(tokens).toLowerCase()
  return ["visible", "hidden", "collapse"].includes(key) ? valueOf(key) : invalid
}

const contentVisibility = (tokens: readonly CssToken[]): Reading<string> => {
  const key = cssText(tokens).toLowerCase()
  return ["visible", "hidden", "auto"].includes(key) ? valueOf(key) : invalid
}

export const focusFacts = (styles: DomStyles, state: DomSnapshot, node: DomNode): FocusFacts => {
  const chain = focusChain(state, node)
  const attrs = state.tree.get(node)!.attributes
  const tag = node.tag
  let native = nativeTags.has(tag) || (tag === "dialog" && attrs.has("open")) || ((tag === "a" || tag === "area") && attrs.has("href"))
  if (tag === "summary") {
    const parent = state.tree.get(node)?.parent
    native = parent?.tag === "details" && parent.children.find((child) => child.tag === "summary") === state.tree.get(node)
  }
  if (["audio", "video"].includes(tag) && attrs.has("controls")) native = true
  const editable = attrs.get("contenteditable")?.toLowerCase()
  if (
    (editable === "" || editable === "true" || editable === "plaintext-only") &&
    !chain.slice(1).some((parent) => ["", "true", "plaintext-only"].includes(state.tree.get(parent)!.attributes.get("contenteditable")?.toLowerCase() ?? "false"))
  )
    native = true
  const explicit = tabindex(attrs.get("tabindex"))
  const disabled =
    (formControl.has(tag) && attrs.has("disabled")) ||
    (tag === "input" && attrs.get("type")?.toLowerCase() === "hidden") ||
    (formControl.has(tag) &&
      chain.slice(1).some((parent, index) => {
        const element = state.tree.get(parent)!
        if (parent.tag !== "fieldset" || !element.attributes.has("disabled")) return false
        const firstLegend = element.children.find((child) => child.tag === "legend")
        return firstLegend === undefined || !chain.slice(0, index + 1).some((item) => state.tree.get(item) === firstLegend)
      }))
  const inertChain = state.modal === undefined || !chain.includes(state.modal) ? chain : chain.slice(0, chain.indexOf(state.modal) + 1)
  const inert = inertChain.filter((item) => state.tree.get(item)!.attributes.has("inert"))
  const ariaHidden = chain.filter((item) => isTrue(state.tree.get(item)!.attributes.get("aria-hidden")))
  const outsideNativeModal = state.modal !== undefined && !chain.includes(state.modal)
  if (!native && !explicit) return { native, explicit, disabled, rendered: false, inert, ariaHidden, outsideNativeModal }
  const exposed = chain.every((item, index) => {
    const snapshot = state.tree.get(item)!
    if (hiddenTags.has(item.tag) || displayOf(styles, state, item) === "none") return false
    if (index === 0 && displayOf(styles, state, item) === "contents") return false
    if (index > 0 && styles.slot(state, item, "content-visibility", "visible", contentVisibility) === "hidden") return false
    if (item.tag === "details" && !snapshot.attributes.has("open") && index > 0) {
      const first = snapshot.children.find((child) => child.tag === "summary")
      if (!chain.slice(0, index).some((candidate) => state.tree.get(candidate) === first)) return false
    }
    return true
  })
  let painted = false
  if (exposed) {
    let value = "visible"
    for (const item of [...chain].reverse()) {
      const read = styles.values(state, item).read("visibility", [], (tokens) => {
        const wide = cssWide(tokens)
        if (wide === "initial" || wide === "revert") return valueOf("visible")
        if (wide === "inherit" || wide === "unset") return valueOf(value)
        return wide === undefined ? visibility(tokens) : unknown(`Visibility uses '${wide}'.`)
      })
      if (read.kind === "unknown") throw new Unsupported(item.site, read.reason)
      if (read.kind === "value") value = read.value
    }
    painted = value === "visible"
  }
  return { native, explicit, disabled, rendered: painted, inert, ariaHidden, outsideNativeModal }
}

export const isFocusable = (facts: FocusFacts): boolean =>
  (facts.native || facts.explicit) && !facts.disabled && facts.rendered && facts.inert.length === 0 && !facts.outsideNativeModal

const lower = ({ native, explicit, disabled, rendered, inert, ariaHidden, outsideNativeModal }: FocusFacts): string =>
  relation("FocusFacts", native, explicit, disabled, rendered, seq(inert.map((node) => node.id)), outsideNativeModal, seq(ariaHidden.map((node) => node.id)))

const isAuthoredModal = (state: DomSnapshot, node: DomNode): boolean => {
  const attrs = state.tree.get(node)!.attributes
  const role = attrs
    .get("role")
    ?.toLowerCase()
    .split(/[\t\n\f\r ]+/)
    .find((item) => item !== "")
  return (role === "dialog" || role === "alertdialog" || node.tag === "dialog") && isTrue(attrs.get("aria-modal"))
}

const fullViewport = (styles: DomStyles, state: DomSnapshot, node: DomNode): boolean => {
  if (!viewportFixed(styles, state, node)) return false
  const values = styles.values(state, node)
  const size = (property: string, defaultValue: string, allowed: readonly string[]): boolean => {
    const value = cssText(styles.tokens(state, node, property, defaultValue)).toLowerCase()
    return allowed.includes(value)
  }
  if (
    !size("width", "auto", ["auto", "100vw", "100%"]) ||
    !size("height", "auto", ["auto", "100vh", "100%"]) ||
    !size("max-width", "none", ["none"]) ||
    !size("max-height", "none", ["none"])
  )
    return false
  return ["top", "right", "bottom", "left"].every((side, index) => {
    const read = values.read(side, ["inset"], (tokens, declaration) => {
      const all = declaration.property === "inset" ? boxParts("inset", tokens) : [tokens]
      if (all === undefined || all.length === 0) return mayBeValid("inset", tokens) ? unknown("the 'inset' value cannot be divided into its sides") : invalid
      const part = cssText(all[index] ?? all[index - 2] ?? all[0]!).toLowerCase()
      return valueOf(part === "0" || part === "0px")
    })
    if (read.kind === "unknown") throw new Unsupported(node.site, read.reason)
    return read.kind === "value" && read.value
  })
}

export interface FocusRequest {
  readonly state: DomSnapshot
  readonly target: DomNode
  readonly site: DomNode["site"]
}

export const inspectFocus = (styles: DomStyles, states: readonly DomSnapshot[], requests: readonly FocusRequest[], rows: Projection[], issues: Incomplete[]): void => {
  const inspect = (state: DomSnapshot): void => {
    const model = new Map<DomNode, FocusFacts>()
    const facts = (node: DomNode): FocusFacts => {
      const computed = model.get(node) ?? focusFacts(styles, state, node)
      model.set(node, computed)
      return computed
    }
    const note = (node: DomNode, owner: DomNode | undefined, proposition: string, property: string, violation: string, detail: Record<string, unknown> = {}): void => {
      const values = facts(node)
      rows.push({
        ...node.site,
        rule: FOCUS,
        proposition,
        property,
        violation,
        witness: {
          control: label(node),
          ...(owner === undefined ? {} : { overlay: label(owner) }),
          environment: describeMedia(state.environment),
          ...values,
          inert: values.inert.map(label),
          ariaHidden: values.ariaHidden.map(label),
          ...detail,
        },
      })
    }
    const modal = state.connected.filter((node) => isAuthoredModal(state, node))
    for (const node of state.connected) {
      try {
        const hidden = focusChain(state, node).some((owner) => isTrue(state.tree.get(owner)!.attributes.get("aria-hidden")))
        if (hidden) {
          const value = facts(node)
          if (value.native || value.explicit)
            note(
              node,
              value.ariaHidden[0],
              relation("ExposedFocusable", lower(value)),
              "A focusable control remains exposed to assistive technology.",
              "An aria-hidden subtree still contains a focusable control."
            )
        }

        for (const overlay of modal) {
          if (
            displayOf(styles, state, overlay) === "none" ||
            focusChain(state, overlay).some((item) => displayOf(styles, state, item) === "none" || state.tree.get(item)!.attributes.has("inert"))
          )
            continue
          const value = facts(node)
          if (value.native || value.explicit)
            note(
              node,
              overlay,
              relation("ContainedModalFocus", lower(value), focusChain(state, node).includes(overlay)),
              "An active aria-modal dialog contains focus.",
              "A background control remains focusable outside the active aria-modal dialog."
            )
        }
      } catch (error) {
        if (!(error instanceof Unsupported)) throw error
        issues.push({ ...error.site, rule: FOCUS, reason: error.message })
      }
    }
  }

  for (const state of states) inspect(state)
  for (const { state, target, site } of requests) {
    try {
      const targetChain = focusChain(state, target)
      const overlay = targetChain.find((item) => isAuthoredModal(state, item))
      if (overlay === undefined || !fullViewport(styles, state, overlay)) continue
      const background = state.top.findLast((item) => !targetChain.includes(item) && !focusChain(state, item).includes(overlay) && displayOf(styles, state, item) !== "none")
      if (background === undefined) continue
      const foregroundLayer = state.top.indexOf(overlay) + 1
      const backgroundLayer = state.top.indexOf(background) + 1
      rows.push({
        ...site,
        rule: FOCUS,
        proposition: relation("TopLayerPrecedence", overlay.id, background.id, seq(state.top.map((item) => item.id))),
        property: "A viewport-covering dialog requested as the foreground can appear above the active top-layer element.",
        violation: "The author-positioned dialog cannot cover the active browser top layer.",
        witness: { foreground: label(overlay), background: label(background), foregroundLayer, backgroundLayer, requestedFocus: label(target) },
      })
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error
      issues.push({ ...error.site, rule: FOCUS, reason: error.message })
    }
  }
}
