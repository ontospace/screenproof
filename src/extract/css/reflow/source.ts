import { documentContainers } from "../../../frameworks/web/dom/html"
import { Cascade, emptyCell, indexStyleRules, type StyledRule } from "../cascade"
import { canKeyboardFocus, readCssDocument, readInlineDeclarations, type CssDocument, type DocumentElement } from "../document"
import { buildMediaModel, type MediaEnvironment, type MediaModel } from "../media"
import { ROOT_SELECTOR, type DocumentInteraction } from "../selectors"
import { isIdent, parseStylesheets, type CssSite, type CssSource, type Declaration, type Stylesheets } from "../syntax"
import { StyleValues } from "../values"
import { embeddedFonts, type FontAdvances } from "./fonts"

export interface SourceIssue extends CssSite {
  readonly message: string
}

export interface ScreenState {
  readonly focused?: DocumentElement
  readonly interaction?: DocumentInteraction
}

export interface DocumentModel {
  readonly document: CssDocument
  readonly sheet: Stylesheets
  readonly rules: readonly StyledRule[]
  readonly media: MediaModel
  readonly inline: ReadonlyMap<DocumentElement, readonly Declaration[]>
  readonly fonts: ReadonlyMap<string, FontAdvances>
  readonly issues: readonly SourceIssue[]
  readonly interactions: ReadonlySet<"focus" | "hover" | "active">
  readonly usesVerticalClip: boolean
}

const substantive = (node: DocumentElement): boolean => {
  for (let current: DocumentElement | undefined = node; current !== undefined; current = current.parent) {
    if (["head", "script", "style", "link", "meta", "title", "template", "source", "track"].includes(current.tag)) return false
  }
  return true
}

const supportedTree = (document: CssDocument): readonly SourceIssue[] => {
  const blockInP = new Set([
    "address",
    "article",
    "aside",
    "blockquote",
    "details",
    "div",
    "dl",
    "fieldset",
    "figure",
    "footer",
    "form",
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "header",
    "hr",
    "main",
    "nav",
    "ol",
    "p",
    "pre",
    "section",
    "table",
    "ul",
  ])
  const issues: SourceIssue[] = []
  for (const node of document.elements) {
    if (!substantive(node)) continue
    const htmlReparents = ["thead", "tbody", "tfoot", "tr", "td", "th", "caption", "colgroup", "col"].includes(node.tag)
    for (let parent = node.parent; parent !== undefined; parent = parent.parent) {
      if ((parent.tag === "p" && blockInP.has(node.tag)) || (parent.tag === node.tag && ["a", "button", "form"].includes(node.tag))) {
        issues.push({ file: node.file, line: node.line, message: `HTML tree repair for <${node.tag}> inside <${parent.tag}> needs the rendered DOM.` })
        break
      }
    }
    if (htmlReparents) issues.push({ file: node.file, line: node.line, message: "HTML table insertion modes and foster parenting require the rendered DOM." })
    if (node.attributes.has("popover")) issues.push({ file: node.file, line: node.line, message: "Popover visibility depends on top-layer state." })
  }
  return issues
}

const layoutProperty = (property: string): boolean =>
  !["color", "background", "background-color", "outline", "outline-color", "text-decoration-color", "border-color", "opacity", "cursor", "caret-color"].includes(property)

const activeStates = (rules: readonly StyledRule[]): DocumentModel["interactions"] => {
  const found = new Set<"focus" | "hover" | "active">()
  for (const rule of rules) {
    if (!rule.declarations.some(({ property }) => layoutProperty(property))) continue
    for (let index = 0; index + 1 < rule.selector.length; index += 1) {
      const name = rule.selector[index + 1]
      if (rule.selector[index]?.value !== ":") continue
      if (isIdent(name, "hover")) found.add("hover")
      if (isIdent(name, "active")) found.add("active")
      if (["focus", "focus-visible", "focus-within"].some((state) => isIdent(name, state))) found.add("focus")
    }
  }
  return found
}

export const prepareDocument = (document: CssDocument, files: readonly CssSource[], maxStates: number): DocumentModel => {
  const sheet = parseStylesheets(document.sheets, files)
  const rules = indexStyleRules(sheet)
  const inline = new Map<DocumentElement, readonly Declaration[]>()
  const issues = [...document.issues.map((message) => ({ file: document.file, line: 1, message })), ...sheet.issues, ...supportedTree(document)]
  for (const node of document.elements) {
    if (!node.attributes.has("style")) continue
    const parsed = readInlineDeclarations(node)
    if (parsed === undefined) issues.push({ file: node.file, line: node.line, message: "Cannot lower the element's inline CSS declarations." })
    else inline.set(node, parsed)
  }
  const states = activeStates(rules)
  const media = buildMediaModel([...sheet.rules, ...sheet.keyframes], maxStates, false)
  if (media.exceeded) issues.push({ file: document.file, line: 1, message: "Screen media conditions exceeded the configured state budget." })
  const overlap = [...rules.flatMap((item) => item.declarations), ...[...inline.values()].flat()]
  return {
    document,
    sheet,
    rules,
    media,
    inline,
    fonts: embeddedFonts(sheet.fonts ?? []),
    issues,
    interactions: states,
    usesVerticalClip: overlap.some(({ property }) =>
      ["overflow", "overflow-x", "overflow-y", "all", "line-clamp", "max-lines", "-webkit-line-clamp", "position"].includes(property)
    ),
  }
}

export const readLayoutDocument = (source: CssSource, available: ReadonlyMap<string, CssSource>): CssDocument | undefined => {
  const settings = { collectText: true, allowInlineStyle: true }
  // Keep exact source lines even when the browser inserts html/head/body.
  const exact = readCssDocument(source, available, settings)
  if (exact?.root.children.some((node) => node.tag === "head")) return exact
  return readCssDocument({ ...source, source: documentContainers(source.source) }, available, settings) ?? exact
}

export const styleAccess = (model: DocumentModel, environment: MediaEnvironment, state: ScreenState): ((node: DocumentElement) => StyleValues) => {
  const memo = new Map<DocumentElement, StyleValues>()
  return (node) => {
    const old = memo.get(node)
    if (old !== undefined) return old
    const values = new StyleValues(
      new Cascade({
        rules: model.rules,
        sheet: model.sheet,
        media: model.media,
        environment,
        anchor: ROOT_SELECTOR,
        cell: emptyCell(),
        knownFileOrder: true,
        document: {
          subject: node,
          root: model.document.root,
          ...(state.focused === undefined ? {} : { focused: state.focused }),
          ...(state.interaction === undefined ? {} : { interaction: state.interaction }),
        },
        inlineDeclarations: model.inline,
      }),
      {}
    )
    memo.set(node, values)
    return values
  }
}

export const screenStates = function* (model: DocumentModel): Iterable<ScreenState> {
  const { interactions, document } = model
  const targets = document.elements.filter(substantive)
  const focusTargets = interactions.has("focus") ? targets.filter((node) => canKeyboardFocus(node) || (node.attributes.has("tabindex") && !node.attributes.has("disabled"))) : []
  const pointerTargets: readonly (DocumentElement | undefined)[] = interactions.has("hover") ? [undefined, ...targets] : [undefined]
  const pressTargets: readonly (DocumentElement | undefined)[] = interactions.has("active") ? [undefined, ...targets] : [undefined]
  for (const focused of [undefined, ...focusTargets]) {
    for (const pointer of pointerTargets) {
      const hover = pointer === undefined ? {} : { hovered: pointer }
      const focusModes = focused === undefined ? [undefined] : [true, false]
      for (const focusVisible of focusModes) {
        for (const pressed of pressTargets) {
          // The pointer can move during a press. Keyboard focus can likewise
          // remain on a different subject while hover and active styles apply.
          const interaction = { ...hover, ...(focusVisible === undefined ? {} : { focusVisible }), ...(pressed === undefined ? {} : { pressed }) }
          yield focused === undefined ? { interaction } : { focused, interaction }
        }
      }
    }
  }
}

const criticalKinds = new Set(["money", "price", "fee", "total", "quantity", "legal", "consent", "terms", "id", "date"])
const schemaMoney = new Set(["price", "pricecurrency", "lowprice", "highprice", "totalpaymentdue", "paymentdue"])
const checkoutSchema = new Set(["offer", "aggregateoffer", "pricespecification", "unitpricespecification", "invoice", "order"])

const schema = (value: string): string | undefined => {
  const text = value.toLowerCase()
  for (const prefix of ["https://schema.org/", "http://schema.org/"]) if (text.startsWith(prefix)) return text.slice(prefix.length)
  return undefined
}

export const criticalField = (node: DocumentElement): DocumentElement | undefined => {
  for (let current: DocumentElement | undefined = node; current !== undefined; current = current.parent) {
    const mark = current.attributes.get("data-screenproof-critical")
    if (mark !== undefined && (mark === "" || criticalKinds.has(mark.toLowerCase()))) return current
    const encoded = current.attributes.get("itemprop")?.toLowerCase()
    if (encoded !== undefined && schemaMoney.has(schema(encoded) ?? encoded)) {
      for (let scope = current.parent; scope !== undefined; scope = scope.parent) {
        if (!scope.attributes.has("itemscope")) continue
        const type = scope.attributes.get("itemtype")
        if (type !== undefined && checkoutSchema.has(schema(type) ?? "")) return current
        break
      }
    }
  }
  return undefined
}

const controlRoles = new Set(["button", "link", "menuitem", "option", "checkbox", "switch", "radio", "slider", "combobox", "textbox", "spinbutton", "searchbox", "tab"])
export const controlType = (node: DocumentElement): boolean =>
  ["button", "input", "select", "textarea", "summary"].includes(node.tag) ||
  (node.tag === "a" && node.attributes.has("href")) ||
  (node.attributes
    .get("role")
    ?.trim()
    .split(" ")
    .some((role) => controlRoles.has(role.toLowerCase())) ??
    false)
