import type { JsxElement, JsxFragment, JsxSelfClosingElement, JsxTagNameExpression, Node } from "../../../lang/ts"
import { DomNode, Unsupported } from "./model"
import { RecordValue, Scope, expectPrimitive, expectString, type Value } from "./values"
import type { DomVm, Eval } from "./vm"

const unitless = new Set([
  "animationIterationCount",
  "aspectRatio",
  "flex",
  "flexGrow",
  "flexShrink",
  "fontWeight",
  "gridColumn",
  "gridRow",
  "lineHeight",
  "opacity",
  "order",
  "scale",
  "zIndex",
  "zoom",
])
const booleanAttributes = new Set(["autoFocus", "disabled", "hidden", "inert", "multiple", "open", "readOnly", "required", "controls", "checked"])
const attributeNames: Readonly<Record<string, string>> = {
  className: "class",
  htmlFor: "for",
  tabIndex: "tabindex",
  readOnly: "readonly",
  autoFocus: "autofocus",
}
const supportedEvents: Readonly<Record<string, string>> = {
  onClick: "click",
  onTransitionEnd: "transitionend",
  onAnimationEnd: "animationend",
  onFocus: "focus",
  onBlur: "blur",
  onPointerDown: "pointerdown",
}
const entities: Readonly<Record<string, string>> = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'", nbsp: "\u00a0" }

const decode = (raw: string, site: ReturnType<DomVm["site"]>): string =>
  raw.replace(/&(#x[\da-f]+|#\d+|[a-z][a-z\d]*);/gi, (entity, code: string) => {
    if (!code.startsWith("#")) {
      if (entities[code] === undefined) throw new Unsupported(site, `JSX entity '${entity}' needs HTML entity expansion.`)
      return entities[code]
    }
    const n = code.slice(0, 2).toLowerCase() === "#x" ? Number.parseInt(code.slice(2), 16) : Number.parseInt(code.slice(1), 10)
    if (n < 0 || n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff)) throw new Unsupported(site, "Invalid JSX numeric character reference.")
    return String.fromCodePoint(n)
  })

const serializeStyle = (vm: DomVm, node: Node, value: Value): string => {
  const site = vm.site(node)
  if (!(value instanceof RecordValue)) throw new Unsupported(site, "The JSX style value is not a resolved CSS declaration object.")
  const output: string[] = []
  for (const [key, raw] of value.fields) {
    if (raw == null || typeof raw === "boolean" || raw === "") continue
    const property = key.startsWith("--") ? key : key.replace(/^ms-/, "-ms-").replace(/[A-Z]/g, (c) => "-" + c.toLowerCase())
    const declaration = typeof raw === "number" && raw !== 0 && !unitless.has(key) && !key.startsWith("--") ? `${raw}px` : expectString(raw, site)
    output.push(`${property}: ${declaration};`)
  }
  return output.join(" ")
}

export const mount = (vm: DomVm, parent: DomNode, value: Value, site: DomNode["site"]): void => {
  if (value instanceof DomNode) {
    vm.tree.insert(parent, value)
    return
  }
  if (Array.isArray(value)) {
    for (const item of value) mount(vm, parent, item, site)
    return
  }
  if (value == null || typeof value === "boolean" || typeof value === "string" || typeof value === "number" || typeof value === "bigint") return
  throw new Unsupported(site, "The JSX child is not a resolved DOM element or primitive.")
}

const tagValue = async function* (vm: DomVm, tag: JsxTagNameExpression, scope: Scope): Eval {
  if (vm.ts.isIdentifier(tag) || vm.ts.isPropertyAccessExpression(tag)) return yield* vm.evaluate(tag, scope)
  throw new Unsupported(vm.site(tag), "Namespace-qualified JSX needs a foreign DOM model.")
}

export const evaluateJsx = async function* (vm: DomVm, node: JsxElement | JsxSelfClosingElement | JsxFragment, scope: Scope): Eval {
  const { ts } = vm
  const site = vm.site(node)
  const children: Value[] = []
  const element = ts.isJsxFragment(node) ? undefined : ts.isJsxElement(node) ? node.openingElement : node
  const props = new RecordValue()
  if (element !== undefined) {
    for (const attribute of element.attributes.properties) {
      if (ts.isJsxSpreadAttribute(attribute)) {
        const value = yield* vm.evaluate(attribute.expression, scope)
        if (!(value instanceof RecordValue)) throw new Unsupported(site, "JSX spread attributes require a resolved props object.")
        for (const [key, item] of value.fields) props.fields.set(key, item)
        continue
      }
      if (!ts.isIdentifier(attribute.name)) throw new Unsupported(site, "Namespace-qualified JSX attributes are outside the DOM model.")
      const name = attribute.name.text
      const init = attribute.initializer
      if (init === undefined) props.fields.set(name, true)
      else if (ts.isStringLiteral(init)) props.fields.set(name, decode(init.text, site))
      else if (ts.isJsxExpression(init)) props.fields.set(name, init.expression === undefined ? undefined : yield* vm.evaluate(init.expression, scope))
      else props.fields.set(name, yield* vm.evaluate(init, scope))
    }
  }

  if (ts.isJsxElement(node) || ts.isJsxFragment(node)) {
    for (const child of node.children) {
      if (ts.isJsxText(child)) {
        const text = decode(child.text, site).trim()
        if (text !== "") children.push(text)
      } else if (ts.isJsxExpression(child)) {
        if (child.expression !== undefined) children.push(yield* vm.evaluate(child.expression, scope))
      } else children.push(yield* evaluateJsx(vm, child, scope))
    }
  }
  if (element === undefined) return children
  if (children.length > 0) props.fields.set("children", children.length === 1 ? children[0] : children)
  const tag = element.tagName
  const name = ts.isIdentifier(tag) ? tag.text : undefined
  if (name === undefined || /^[A-Z]/.test(name)) {
    const component = yield* tagValue(vm, tag, scope)
    return await vm.invoke(component, [props], site)
  }
  if (name.includes("-") || name === "svg" || name === "math" || name === "slot" || name === "template")
    throw new Unsupported(site, `JSX element <${name}> needs foreign or custom element semantics.`)
  const result = vm.tree.make(name, site)
  for (const [key, value] of props.fields) {
    if (key === "key" || key === "children" || value == null) continue
    if (key === "style") {
      vm.tree.attr(result, "style", serializeStyle(vm, node, value))
      continue
    }
    if (key === "ref" || key === "dangerouslySetInnerHTML") throw new Unsupported(site, `JSX '${key}' needs commit or HTML insertion semantics.`)
    if (key.startsWith("on")) {
      const event = supportedEvents[key]
      if (event === undefined) throw new Unsupported(site, `JSX event '${key}' needs framework event routing.`)
      vm.events.add(result, event, value, undefined, site)
      continue
    }
    const attr = attributeNames[key] ?? key.toLowerCase()
    if (booleanAttributes.has(key)) {
      if (value) vm.tree.attr(result, attr, "")
    } else if (typeof value !== "boolean" || key.startsWith("aria-") || key.startsWith("data-") || key === "contentEditable") {
      vm.tree.attr(result, attr, String(expectPrimitive(value, site)))
    }
  }
  mount(vm, result, props.fields.get("children"), site)
  return result
}
