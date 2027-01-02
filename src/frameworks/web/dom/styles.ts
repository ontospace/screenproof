import { animationSlot, initialAnimation, type AnimationValues } from "../../../extract/css/animation-values"
import { Cascade, cssWide, emptyCell, indexStyleRules, unknown, unset, valueOf, type Reading, type StyledRule } from "../../../extract/css/cascade"
import { buildMediaModel, type MediaModel } from "../../../extract/css/media"
import { selectorStates } from "../../../extract/css/selectors"
import { cssText, parseStylesheets, tokenizeCss, type CssSource, type CssToken, type Stylesheets } from "../../../extract/css/syntax"
import { StyleValues } from "../../../extract/css/values"
import { type DomSnapshot, type InputDocument, type DomNode, Unsupported } from "./model"

export class DomStyles {
  readonly sheet: Stylesheets
  readonly rules: readonly StyledRule[]
  readonly media: MediaModel
  readonly markers: ReadonlyMap<string, string>
  readonly hoverRelevant: boolean
  readonly inline = new WeakMap<DomSnapshot, readonly StyledRule[]>()
  readonly styles = new WeakMap<DomSnapshot, Map<DomNode, StyleValues>>()
  readonly cascades = new WeakMap<StyleValues, Cascade>()
  constructor(
    readonly input: InputDocument,
    allCss: readonly CssSource[],
    cap: number
  ) {
    this.sheet = parseStylesheets(input.styleSources, allCss)
    this.media = buildMediaModel([...this.sheet.rules, ...this.sheet.keyframes], cap, true)
    const occupied = [...allCss.map((item) => item.source), ...(input.html?.elements.flatMap((element) => [...element.attributes.keys()]) ?? [])].join("\n").toLowerCase()
    let prefix = "data-screenproof-dom-state-"
    while (occupied.includes(prefix)) prefix += "x"
    this.markers = new Map(["hover", "open", "popover-open", "modal"].map((key) => [key, prefix + key]))
    this.rules = indexStyleRules(this.sheet, this.markers)
    this.hoverRelevant = indexStyleRules(this.sheet).some((row) => row.selectors.some((selector) => selectorStates(selector).includes("hover")))
  }

  private inlineRules(state: DomSnapshot): readonly StyledRule[] {
    const cached = this.inline.get(state)
    if (cached !== undefined) return cached
    const rules: StyledRule[] = []
    for (const node of state.connected) {
      const element = state.tree.get(node)!
      const code = element.attributes.get("style")
      if (code === undefined) continue
      if ([...element.attributes.keys()].some((name) => name.startsWith(this.markers.get("hover")!.slice(0, -5)) && ![...this.markers.values()].includes(name)))
        throw new Unsupported(node.site, "A DOM attribute conflicts with internal stylesheet state projection.")
      const source = { filePath: node.site.file, source: `* { ${code} }` }
      const compiled = parseStylesheets([source])
      if (compiled.issues.length !== 0 || compiled.rules.length !== 1 || compiled.keyframes.length !== 0)
        throw new Unsupported(node.site, "Cannot parse the element's style declaration block.")
      const rule = indexStyleRules(compiled)[0]!
      const attr = `${this.markers.get("hover")}-inline-${node.id}`
      ;(element.attributes as Map<string, string>).set(attr, "")
      rules.push({
        ...rule,
        entry: this.input.styleSources.at(-1)?.filePath ?? this.input.path,
        // Inline normal and important origins respectively outrank author
        // declarations of the same importance, independent of specificity.
        layer: [],
        declarations: rule.declarations.map((decl) => ({ ...decl, order: this.maxOrder + decl.order + 1 })),
        selectors: [
          {
            ...rule.selectors[0]!,
            specificity: [Number.MAX_SAFE_INTEGER, 0, 0],
            compounds: [{ ...rule.selectors[0]!.compounds[0]!, formula: { kind: "atom", predicate: { kind: "attribute", name: attr } } }],
          },
        ],
      })
      if (rule.declarations.some((decl) => decl.important) && this.rules.some((item) => item.layer.length > 0 && item.declarations.some((decl) => decl.important)))
        throw new Unsupported(node.site, "The CSS projection does not order inline important declarations against author layers.")
    }
    this.inline.set(state, rules)
    return rules
  }

  private get maxOrder(): number {
    return this.sheet.rules.at(-1)?.declarations.at(-1)?.order ?? 0
  }

  values(state: DomSnapshot, node: DomNode): StyleValues {
    const cache = this.styles.get(state) ?? new Map()
    this.styles.set(state, cache)
    const cached = cache.get(node)
    if (cached !== undefined) return cached
    const subject = state.tree.get(node)
    if (subject === undefined) throw new Unsupported(node.site, "Styles of detached elements are outside the computed style model.")
    const focused = state.focused === undefined ? undefined : state.tree.get(state.focused)
    const shadow = subject.parent?.tag === "#shadow-root" || this.shadowScope(subject)
    const rules = [...(shadow ? [] : this.rules), ...this.inlineRules(state)]
    const cascade = new Cascade({
      rules,
      sheet: this.sheet,
      media: this.media,
      environment: state.environment,
      anchor: rules[0]?.selectors[0] ?? indexStyleRules(parseStylesheets([{ filePath: node.site.file, source: "* { display: block }" }]))[0]!.selectors[0]!,
      cell: emptyCell(),
      knownFileOrder: this.input.styleOrderKnown,
      document: { subject, root: state.root, ...(focused === undefined ? {} : { focused }) },
    })
    const values = new StyleValues(cascade, {})
    this.cascades.set(values, cascade)
    cache.set(node, values)
    return values
  }

  private shadowScope(element: import("../../../extract/css/document").DocumentElement): boolean {
    for (let parent = element.parent; parent !== undefined; parent = parent.parent) if (parent.tag === "#shadow-root") return true
    return false
  }

  keyframes(state: DomSnapshot, node: DomNode, name: string) {
    return this.cascades.get(this.values(state, node))!.keyframes(name)
  }

  slot<T>(state: DomSnapshot, node: DomNode, name: string, fallback: T, read: (value: readonly CssToken[]) => Reading<T>): T {
    const value = this.values(state, node).read(name, [], (tokens) => {
      const wide = cssWide(tokens)
      if (wide === "initial" || wide === "unset") return unset
      if (wide !== undefined) return unknown(`'${name}' depends on ${wide}.`)
      return read(tokens)
    })
    if (value.kind === "unknown") throw new Unsupported(node.site, value.reason)
    return value.kind === "value" ? value.value : fallback
  }

  tokens(state: DomSnapshot, node: DomNode, name: string, fallback: string): readonly CssToken[] {
    return this.slot(state, node, name, tokenizeCss(fallback), valueOf)
  }

  animations(state: DomSnapshot, node: DomNode): readonly AnimationValues[] {
    const values = this.values(state, node)
    const read = <K extends keyof AnimationValues>(slot: K, css: string): readonly AnimationValues[K][] => {
      const result = values.read(css, ["animation"], (tokens, declaration) => animationSlot(slot, tokens, declaration))
      if (result.kind === "unknown") throw new Unsupported(node.site, result.reason)
      return result.kind === "value" ? result.value : [initialAnimation[slot]]
    }
    const names = read("name", "animation-name")
    if (names.every((name) => name === null)) return []
    const duration = read("duration", "animation-duration")
    const delay = read("delay", "animation-delay")
    const iteration = read("iteration", "animation-iteration-count")
    const play = read("play", "animation-play-state")
    const timeline = read("timeline", "animation-timeline")
    const fill = read("fill", "animation-fill-mode")
    const direction = read("direction", "animation-direction")
    const composition = read("composition", "animation-composition")
    const at = <T>(items: readonly T[], index: number): T => items[index % items.length]!
    return names.map((name, i) => ({
      ...initialAnimation,
      name,
      duration: at(duration, i),
      delay: at(delay, i),
      iteration: at(iteration, i),
      play: at(play, i),
      timeline: at(timeline, i),
      fill: at(fill, i),
      direction: at(direction, i),
      composition: at(composition, i),
    }))
  }
}

const inlineDisplay = new Set([
  "a",
  "abbr",
  "b",
  "bdi",
  "bdo",
  "cite",
  "code",
  "em",
  "i",
  "label",
  "mark",
  "q",
  "ruby",
  "s",
  "samp",
  "small",
  "span",
  "strong",
  "sub",
  "sup",
  "time",
  "u",
  "var",
])
const neverDisplay = new Set(["head", "link", "meta", "noscript", "script", "style", "template", "title"])
const inlineBlockDisplay = new Set(["button", "img", "input", "select", "textarea", "canvas", "video", "audio"])
const displayWords = new Set([
  "none",
  "contents",
  "block",
  "inline",
  "inline-block",
  "list-item",
  "flow-root",
  "flex",
  "inline-flex",
  "grid",
  "inline-grid",
  "table",
  "inline-table",
  "table-row",
  "table-row-group",
  "table-header-group",
  "table-footer-group",
  "table-column",
  "table-column-group",
  "table-cell",
  "table-caption",
])
const multiDisplay = new Set(["block flow", "block flow-root", "block flex", "block grid", "inline flow", "inline flow-root", "inline flex", "inline grid"])
export const displayOf = (styles: DomStyles, state: DomSnapshot, node: DomNode): string => {
  const attrs = state.tree.get(node)?.attributes
  const defaultDisplay =
    neverDisplay.has(node.tag) ||
    attrs?.has("hidden") === true ||
    (node.tag === "dialog" && attrs?.has("open") !== true) ||
    (attrs?.has("popover") === true && !state.top.includes(node))
      ? "none"
      : inlineDisplay.has(node.tag) || node.tag.includes("-")
        ? "inline"
        : inlineBlockDisplay.has(node.tag)
          ? "inline-block"
          : "block"
  return styles.slot(state, node, "display", defaultDisplay, (tokens) => {
    const text = cssText(tokens).toLowerCase()
    if (displayWords.has(text)) return valueOf(text)
    return multiDisplay.has(text) ? valueOf(text === "inline flow" ? "inline" : text) : unknown(`Unsupported display value '${text}'.`)
  })
}
