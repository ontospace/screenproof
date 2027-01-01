import { Cascade, cssWide, emptyCell, indexStyleRules, invalid, unknown, valueOf, type StyledRule } from "../cascade"
import { readInlineDeclarations, type CssDocument, type DocumentElement, type DocumentText } from "../document"
import { buildMediaModel, type MediaEnvironment, type MediaModel } from "../media"
import { LayoutUnsupported } from "../reflow/geometry"
import { ROOT_SELECTOR, type DocumentInteraction } from "../selectors"
import {
  cssText,
  isIdent,
  isSymbol,
  matchingEnd,
  parseStylesheets,
  tokenizeCss,
  topLevelIndex,
  trimCss,
  type CssSource,
  type CssToken,
  type Declaration,
  type Stylesheets,
} from "../syntax"
import { StyleValues } from "../values"

export const readingFlows = ["normal", "source-order", "flex-visual", "flex-flow", "grid-rows", "grid-columns", "grid-order"] as const
export type ReadingFlow = (typeof readingFlows)[number]
export type Direction = "ltr" | "rtl"

/** Each direction is a real DOM state: selectors and HTML directionality see
 * the changed root attribute, while explicit descendants keep their attrs. */
export const withDirection = (document: CssDocument, direction: Direction): CssDocument => {
  const elements: DocumentElement[] = []
  const text = new Map<DocumentElement, readonly DocumentText[]>()
  const copy = (old: DocumentElement, parent?: DocumentElement): DocumentElement => {
    const attributes = parent === undefined ? new Map(old.attributes).set("dir", direction) : old.attributes
    const previous = parent?.children.at(-1)
    const next: DocumentElement = {
      file: old.file,
      line: old.line,
      order: old.order,
      tag: old.tag,
      attributes,
      children: [],
      ...(parent === undefined ? {} : { parent }),
      ...(previous === undefined ? {} : { previous }),
    }
    elements.push(next)
    parent?.children.push(next)
    const chunks = document.text?.get(old)
    if (chunks !== undefined) text.set(next, chunks)
    for (const child of old.children) copy(child, next)
    return next
  }
  const root = copy(document.root)
  return { ...document, root, body: elements.find((node) => node.tag === "body")!, elements, text }
}

const featureDeclaration = (tokens: readonly CssToken[], readingFlowSupported: boolean): boolean | undefined => {
  const colon = topLevelIndex(tokens, 0, (token) => isSymbol(token, ":"))
  if (colon < 1) return undefined
  const property = cssText(trimCss(tokens.slice(0, colon))).toLowerCase()
  const value = cssText(trimCss(tokens.slice(colon + 1))).toLowerCase()
  if (property === "reading-flow") return readingFlowSupported && readingFlows.some((flow) => flow === value)
  if (property === "reading-order") {
    const parsed = integer(trimCss(tokens.slice(colon + 1)))
    return parsed === undefined ? undefined : readingFlowSupported
  }
  if (property === "display" && ["block", "inline", "inline-block", "none", "contents", "flow-root", "flex", "inline-flex", "grid", "inline-grid"].includes(value)) return true
  return undefined
}

const featureTest = (tokens: readonly CssToken[], readingFlowSupported: boolean): boolean | undefined => {
  const terms = trimCss(tokens)
  if (terms.length === 0) return undefined
  const not = isIdent(terms[0], "not")
  const query = not ? trimCss(terms.slice(1)) : terms
  if (!isSymbol(query[0], "(") || matchingEnd(query, 0) !== query.length - 1) return undefined
  const value = featureDeclaration(trimCss(query.slice(1, -1)), readingFlowSupported)
  return value === undefined ? undefined : not ? !value : value
}

const supportCondition = (raw: string, readingFlowSupported: boolean): boolean | undefined => {
  const tokens = tokenizeCss(raw)
  if (!isSymbol(tokens[0], "@") || !isIdent(tokens[1], "supports")) return undefined
  return featureTest(tokens.slice(2), readingFlowSupported)
}

const supportRules = (rules: readonly StyledRule[], readingFlowSupported: boolean): readonly StyledRule[] =>
  rules.flatMap((rule) => {
    const opaque = rule.opaque.map((value) => ({ value, applies: supportCondition(value, readingFlowSupported) }))
    if (opaque.some(({ applies }) => applies === false)) return []
    return [{ ...rule, opaque: opaque.filter(({ applies }) => applies === undefined).map(({ value }) => value) }]
  })

export interface StyleSource {
  readonly sheet: Stylesheets
  readonly rules: readonly StyledRule[]
  readonly media: MediaModel
  readonly paths: ReadonlySet<string>
}

export const styleSource = (document: CssDocument, available: readonly CssSource[], cap: number, readingFlowSupported: boolean): StyleSource => {
  const sheet = parseStylesheets(document.sheets, available)
  const rules = supportRules(indexStyleRules(sheet), readingFlowSupported)
  return { sheet, rules, media: buildMediaModel(rules, cap, false), paths: new Set([...document.sheets.map(({ filePath }) => filePath), ...sheet.rules.map(({ file }) => file)]) }
}

export interface InteractionState {
  readonly focused?: number
  readonly hovered?: number
  readonly pressed?: number
  readonly focusVisible?: boolean
}

export const valuesFor = (document: CssDocument, source: StyleSource, environment: MediaEnvironment, state: InteractionState): ((node: DocumentElement) => StyleValues) => {
  const inlineDeclarations = new Map<DocumentElement, readonly Declaration[]>()
  const byOrder = new Map(document.elements.map((node) => [node.order, node]))
  const focused = state.focused === undefined ? undefined : byOrder.get(state.focused)
  const hovered = state.hovered === undefined ? undefined : byOrder.get(state.hovered)
  const pressed = state.pressed === undefined ? undefined : byOrder.get(state.pressed)
  const interaction: DocumentInteraction = {
    ...(hovered === undefined ? {} : { hovered }),
    ...(pressed === undefined ? {} : { pressed }),
    ...(state.focusVisible === undefined ? {} : { focusVisible: state.focusVisible }),
  }
  for (const node of document.elements) {
    if (!node.attributes.has("style")) continue
    const declarations = readInlineDeclarations(node)
    if (declarations === undefined) throw new LayoutUnsupported(node, "The inline style did not parse as one CSS declaration block.")
    inlineDeclarations.set(node, declarations)
  }
  const cache = new Map<DocumentElement, StyleValues>()
  return (node) => {
    const prior = cache.get(node)
    if (prior !== undefined) return prior
    const cascade = new Cascade({
      ...source,
      environment,
      anchor: ROOT_SELECTOR,
      cell: emptyCell(),
      knownFileOrder: true,
      document: { subject: node, root: document.root, ...(focused === undefined ? {} : { focused }), interaction },
      inlineDeclarations,
    })
    const styles = new StyleValues(cascade, {})
    cache.set(node, styles)
    return styles
  }
}

const integer = (tokens: readonly CssToken[]): number | undefined => {
  const token = tokens[0]
  if (tokens.length !== 1 || token?.kind !== "number") return undefined
  const chars = token.value.startsWith("-") || token.value.startsWith("+") ? token.value.slice(1) : token.value
  if (chars.length === 0 || [...chars].some((c) => c < "0" || c > "9")) return undefined
  return Math.max(-2_147_483_648, Math.min(2_147_483_647, Number(token.value)))
}

export const orderProperty = (values: (node: DocumentElement) => StyleValues, node: DocumentElement, property: "order" | "reading-order"): number => {
  const selected = values(node).read<number | "inherit">(property, [], (tokens) => {
    const wide = cssWide(tokens)
    if (wide === "inherit") return valueOf("inherit" as const)
    if (wide === "initial" || wide === "unset" || wide === "revert") return valueOf(0)
    if (wide !== undefined || isIdent(tokens[0], "calc") || isIdent(tokens[0], "min") || isIdent(tokens[0], "max") || isIdent(tokens[0], "clamp"))
      return unknown(`CSS '${property}: ${cssText(tokens)}' needs additional integer evaluation.`)
    const value = integer(tokens)
    return value === undefined ? invalid : valueOf(value)
  })
  if (selected.kind === "unknown") throw new LayoutUnsupported(node, selected.reason)
  if (selected.kind !== "value") return 0
  if (selected.value !== "inherit") return selected.value
  return node.parent === undefined ? 0 : orderProperty(values, node.parent, property)
}

export const interactionStates = function* (document: CssDocument, source: StyleSource, potential: (node: DocumentElement) => boolean): IterableIterator<InteractionState> {
  const states = new Set<string>()
  // Inspect the selector formula, not its spelling. Invariants also hold over
  // the conservative combination of modeled focus and pointer targets.
  for (const rule of source.rules) {
    for (const selector of rule.selectors)
      for (const compound of selector.compounds) {
        type Formula = typeof compound.formula
        const visit = (part: Formula): void => {
          if (part.kind === "atom" && part.predicate.kind === "state") states.add(part.predicate.name)
          else if (part.kind === "and" || part.kind === "or") for (const term of part.terms) visit(term)
          else if (part.kind === "not") visit(part.term)
        }
        visit(compound.formula)
      }
  }
  const rendered = document.elements.filter((node) => node.order >= document.body.order)
  const focus = [undefined, ...(["focus", "focus-within", "focus-visible"].some((state) => states.has(state)) ? rendered.filter(potential) : [])]
  const hover = [undefined, ...(states.has("hover") || states.has("active") ? rendered : [])]
  for (const focused of focus)
    for (const hovered of hover)
      for (const pressed of [undefined, ...(states.has("active") && hovered !== undefined ? [hovered] : [])])
        for (const focusVisible of focused === undefined || !states.has("focus-visible") ? [undefined] : [true, false]) {
          yield {
            ...(focused === undefined ? {} : { focused: focused.order }),
            ...(hovered === undefined ? {} : { hovered: hovered.order }),
            ...(pressed === undefined ? {} : { pressed: pressed.order }),
            ...(focusVisible === undefined ? {} : { focusVisible }),
          }
        }
}
