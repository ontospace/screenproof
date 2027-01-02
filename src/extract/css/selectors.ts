import { pseudoElementOf, pseudoHost, type PseudoHost } from "./pseudo-elements"
import type { SelectorComponent } from "lightningcss"
import { htmlNamespace, parseSelectors, printSelector } from "../../lang/css/selector"
import { compareSpecificity, maxSpecificity, selectorSpecificity as typedSpecificity, zeroSpecificity, type Specificity } from "../../lang/css/specificity"
import { within, type DocumentElement } from "./document"
import { matchesSiblingIndex, siblingIndex, type SiblingIndex } from "./nth-selector"
import { andTruth, negateTruth, orTruth, type Truth } from "./media"
import type { CssSelector } from "./syntax"

export { compareSpecificity, type Specificity }

type Atom = {
  readonly kind: "tag" | "class" | "id" | "attribute" | "attr-value" | "state" | "namespace"
  readonly name: string
  readonly value?: string
  /** The value is lowercase, and the comparison ignores case. */
  readonly folded?: true
  readonly siblingIndex?: SiblingIndex
}
type Formula =
  | { readonly kind: "atom"; readonly predicate: Atom }
  | { readonly kind: "and" | "or"; readonly terms: readonly Formula[] }
  | { readonly kind: "not"; readonly term: Formula }
  | { readonly kind: "opaque"; readonly text: string }

interface Compound {
  readonly formula: Formula
  readonly specificity: Specificity
  readonly canonical: string
}

export interface Selector {
  readonly text: string
  readonly specificity: Specificity
  readonly compounds: readonly Compound[]
  readonly combinators: readonly ("child" | "descendant" | "adjacent" | "subsequent")[]
  /** Set when the selector styles a pseudo-element. Tells which elements can have its box. */
  readonly pseudo?: PseudoHost
}

interface Assigned {
  readonly predicate: Atom
  readonly value: boolean
}
export type ElementFacts = ReadonlyMap<string, Assigned>
export interface Match {
  readonly value: Truth
  readonly atom?: Atom
  readonly reason?: string
}

/** Pseudo-classes that a host model tracks as attributes, by pseudo-class name. */
export type StateMarkers = ReadonlyMap<string, string>
const noMarkers: StateMarkers = new Map()

const atom = (predicate: Atom): Formula => ({ kind: "atom", predicate })
const opaque = (component: SelectorComponent): Formula => ({ kind: "opaque", text: printSelector([component]) })

const attributeFormula = (component: Extract<SelectorComponent, { readonly type: "attribute" }>): Formula => {
  const name = component.name.toLowerCase()
  const { operation } = component
  if (component.namespace !== undefined && component.namespace !== null) return opaque(component)
  if (operation === undefined || operation === null) return atom({ kind: "attribute", name })
  const { caseSensitivity } = operation
  if (caseSensitivity === "ascii-case-insensitive") return opaque(component)
  // HTML compares the values of a fixed list of attributes without case, and lightningcss knows that list.
  const folded = name === "dir" || caseSensitivity === "ascii-case-insensitive-if-in-html-element-in-html-document"
  const value = folded ? operation.value.toLowerCase() : operation.value
  if (name === "class" && operation.operator === "includes" && value !== "" && !/[\t\n\f\r ]/.test(value)) return atom({ kind: "class", name: value })
  if (operation.operator !== "equal") return opaque(component)
  if (name === "id") return atom({ kind: "id", name: value })
  return atom({ kind: "attr-value", name, value, ...(folded ? { folded: true as const } : {}) })
}

const dynamicStates = new Set(["hover", "active", "focus", "focus-visible", "focus-within", "first-child", "last-child", "only-child"])

const pseudoClassFormula = (component: Extract<SelectorComponent, { readonly type: "pseudo-class" }>, markers: StateMarkers): Formula => {
  const name = component.kind === "custom" ? component.name : component.kind
  const marker = markers.get(name)
  if (marker !== undefined) return atom({ kind: "attribute", name: marker })
  if (component.kind === "is" || component.kind === "where" || component.kind === "not") {
    const options = component.selectors.map((selector) => compounds(selector, markers))
    if (options.some((option) => option.parts.length !== 1)) return opaque(component)
    const any: Formula = { kind: "or", terms: options.map((option) => option.parts[0]!.formula) }
    return component.kind === "not" ? { kind: "not", term: any } : any
  }
  if (component.kind === "nth-child" || component.kind === "nth-of-type") {
    const index = "of" in component && component.of ? undefined : siblingIndex(component.a, component.b, component.kind === "nth-of-type")
    return index === undefined ? opaque(component) : atom({ kind: "state", name, siblingIndex: index })
  }
  if (component.kind === "dir") return atom({ kind: "state", name: `direction:${component.direction}` })
  // These stylesheets belong to the document, which has no shadow host in its own tree.
  if (component.kind === "host") return { kind: "or", terms: [] }
  if (component.kind === "root") return atom({ kind: "tag", name: "html" })
  return dynamicStates.has(name) ? atom({ kind: "state", name }) : opaque(component)
}

const componentFormula = (component: SelectorComponent, markers: StateMarkers): Formula | undefined => {
  switch (component.type) {
    case "universal":
      return undefined
    case "type":
      return atom({ kind: "tag", name: component.name.toLowerCase() })
    case "class":
    case "id":
      return atom({ kind: component.type, name: component.name })
    case "attribute":
      return attributeFormula(component)
    case "pseudo-class":
      return pseudoClassFormula(component, markers)
    case "namespace":
      return atom({ kind: "namespace", name: component.kind === "named" ? component.prefix : "" })
    default:
      return opaque(component)
  }
}

const relations = { child: "child", descendant: "descendant", "next-sibling": "adjacent", "later-sibling": "subsequent" } as const

const compounds = (components: readonly SelectorComponent[], markers: StateMarkers): { readonly parts: readonly Compound[]; readonly combinators: Selector["combinators"] } => {
  const parts: Compound[] = []
  const combinators: Selector["combinators"][number][] = []
  let current: SelectorComponent[] = []
  const flush = (): void => {
    const terms = current.flatMap((component) => componentFormula(component, markers) ?? [])
    if (current.length === 0) terms.push({ kind: "opaque", text: "" })
    parts.push({ formula: { kind: "and", terms }, specificity: typedSpecificity(current), canonical: JSON.stringify(terms) })
    current = []
  }
  for (const component of components) {
    const relation = component.type === "combinator" && component.value in relations ? relations[component.value as keyof typeof relations] : undefined
    if (relation === undefined) current.push(component)
    else {
      flush()
      combinators.push(relation)
    }
  }
  flush()
  return { parts, combinators }
}

export const compileSelector = (selector: CssSelector, markers: StateMarkers = noMarkers, generated = true): Selector => {
  const { parts, combinators } = compounds(selector.components, markers)
  const name = pseudoElementOf(selector)
  return { text: selector.text, specificity: selector.specificity, compounds: parts, combinators, ...(name === undefined ? {} : { pseudo: pseudoHost(name, generated) }) }
}

/** The typed form of a selector list. Invalid text becomes a selector that no model can match. */
export const parseCssSelectors = (text: string): readonly CssSelector[] =>
  parseSelectors(text) ?? [{ text, components: [{ type: "pseudo-class", kind: "custom", name: "invalid-selector" }], specificity: zeroSpecificity }]

/** Parse a selector list outside a stylesheet. Invalid text gives one selector with an unknown match. */
export const parseSelectorList = (text: string): readonly Selector[] => parseCssSelectors(text).map((selector) => compileSelector(selector))

export const selectorSpecificity = (selector: string): Specificity => maxSpecificity((parseSelectors(selector) ?? []).map((item) => item.specificity))

const keyOf = ({ kind, name, value, folded, siblingIndex }: Atom): string => JSON.stringify([kind, name, value, folded, siblingIndex])

const impliedValue = (facts: ElementFacts, test: Atom): Truth => {
  const exact = facts.get(keyOf(test))
  if (exact !== undefined) return exact.value
  for (const { predicate, value } of facts.values()) {
    if (test.kind === "state" && predicate.kind === "state" && test.name.startsWith("direction:") && predicate.name.startsWith("direction:")) return !value
    if (value) {
      if ((test.kind === "id" || test.kind === "tag" || test.kind === "namespace") && predicate.kind === test.kind) return false
      if (test.kind === "attr-value" && predicate.kind === "attr-value" && test.name === predicate.name) return false
      if (test.kind === "attribute") {
        if (test.name === "id" && predicate.kind === "id") return true
        if (test.name === "class" && predicate.kind === "class") return true
        if (predicate.kind === "attr-value" && predicate.name === test.name) return true
      }
      if (test.kind === "state" && predicate.kind === "state") {
        if (test.name === "focus" && predicate.name === "focus-visible") return true
        if (test.name === "focus-within" && (predicate.name === "focus" || predicate.name === "focus-visible")) return true
      }
    } else if (predicate.kind === "attribute") {
      if ((predicate.name === "id" && test.kind === "id") || (predicate.name === "class" && test.kind === "class")) return false
      if (test.kind === "attr-value" && predicate.name === test.name) return false
    } else if (test.kind === "state" && predicate.kind === "state") {
      if (predicate.name === "focus" && test.name === "focus-visible") return false
      if (predicate.name === "focus-within" && (test.name === "focus" || test.name === "focus-visible")) return false
    }
  }
  return undefined
}

export const assignFact = (facts: ElementFacts, predicate: Atom, value: boolean): ElementFacts | undefined => {
  const known = impliedValue(facts, predicate)
  if (known !== undefined) return known === value ? facts : undefined
  const result = new Map(facts)
  result.set(keyOf(predicate), { predicate, value })
  const asserted = [...result.values()]
  // Rule out conflicts implied by a new fact, whichever fact was assigned first.
  return asserted.every((item) => {
    const others = new Map(result)
    others.delete(keyOf(item.predicate))
    const inference = impliedValue(others, item.predicate)
    return inference === undefined || inference === item.value
  })
    ? result
    : undefined
}

const evaluate = (formula: Formula, atomValue: (atom: Atom) => Truth): Match => {
  if (formula.kind === "opaque") return { value: undefined, reason: `unsupported selector fragment '${formula.text}'` }
  if (formula.kind === "atom") {
    const value = atomValue(formula.predicate)
    if (value === undefined && formula.predicate.siblingIndex !== undefined) return { value, reason: "an actual DOM sibling index is required" }
    return value === undefined ? { value, atom: formula.predicate } : { value }
  }
  if (formula.kind === "not") {
    const result = evaluate(formula.term, atomValue)
    return { ...result, value: negateTruth(result.value) }
  }
  const tests = formula.terms.map((term) => evaluate(term, atomValue))
  const value = (formula.kind === "and" ? andTruth : orTruth)(tests.map((test) => test.value))
  if (value !== undefined) return { value }
  return tests.find((test) => test.atom !== undefined) ?? tests.find((test) => test.value === undefined)!
}

const suffixImplies = (anchor: Selector, queried: Selector): boolean => {
  let current = anchor.compounds.length - 2
  for (let i = queried.compounds.length - 2; i >= 0; i -= 1) {
    const relation = queried.combinators[i]
    const required = queried.compounds[i]!.canonical
    if (relation === "descendant") {
      while (current >= 0 && (anchor.combinators[current] === "descendant" || anchor.combinators[current] === "child") && anchor.compounds[current]!.canonical !== required)
        current -= 1
      if (current < 0 || (anchor.combinators[current] !== "descendant" && anchor.combinators[current] !== "child")) return false
    } else if (current < 0 || anchor.combinators[current] !== relation) return false
    if (anchor.compounds[current]!.canonical !== required) return false
    current -= 1
  }
  return true
}

/** Match the subject compound and prove ancestry only from the model's anchor. */
export const matchSelector = (selector: Selector, anchor: Selector, facts: ElementFacts): Match => {
  const result = evaluate(selector.compounds.at(-1)!.formula, (predicate) => impliedValue(facts, predicate))
  if (result.value !== true || selector.compounds.length === 1) return result
  if (impliedValue(facts, { kind: "tag", name: "html" }) === true) return { value: false }
  if (suffixImplies(anchor, selector)) return result
  return { value: undefined, reason: `actual ancestry or sibling relationships are needed for '${selector.text}'` }
}

export const selectorHasKnownAncestry = (selector: Selector): boolean => selector.compounds.slice(0, -1).every((compound) => knownFormula(compound.formula))

const knownFormula = (formula: Formula): boolean => {
  if (formula.kind === "opaque") return false
  if (formula.kind === "atom") return true
  if (formula.kind === "not") return knownFormula(formula.term)
  return formula.terms.every(knownFormula)
}

const formulaStates = (formula: Formula): readonly string[] => {
  if (formula.kind === "atom") return formula.predicate.kind === "state" ? [formula.predicate.name] : []
  if (formula.kind === "opaque") return ["hover", "active", "focus"].filter((state) => formula.text.includes(`:${state}`))
  return formula.kind === "not" ? formulaStates(formula.term) : formula.terms.flatMap(formulaStates)
}

/** Element states that the selector can test in any compound. */
export const selectorStates = (selector: Selector): readonly string[] => selector.compounds.flatMap((compound) => formulaStates(compound.formula))

export const selectorHasKnownSyntax = (selector: Selector): boolean => selector.compounds.every((part) => knownFormula(part.formula))

const ancestryFeasibility = new WeakMap<Selector, { readonly value: Truth }>()

export const selectorAncestryFeasible = (selector: Selector): Truth => {
  const cached = ancestryFeasibility.get(selector)
  if (cached !== undefined) return cached.value
  const feasible = selector.compounds.slice(0, -1).map((compound, index): Truth => {
    const relation = selector.combinators[index]
    const onlyNonRoot = index > 0 || relation === "adjacent" || relation === "subsequent"
    const empty = new Map<string, Assigned>()
    const states: ElementFacts[] = [onlyNonRoot ? assignFact(empty, { kind: "tag", name: "html" }, false)! : empty]
    let explored = 0
    let opaque = false
    while (states.length > 0 && explored < 96) {
      explored += 1
      const state = states.pop()!
      const result = evaluate(compound.formula, (predicate) => impliedValue(state, predicate))
      if (result.value === true) return true
      if (result.value !== undefined) continue
      if (result.atom === undefined) {
        opaque = true
        continue
      }
      for (const next of [false, true]) {
        const add = assignFact(state, result.atom, next)
        if (add !== undefined) states.push(add)
      }
    }
    return opaque || states.length > 0 ? undefined : false
  })
  const result = andTruth(feasible)
  ancestryFeasibility.set(selector, { value: result })
  return result
}

export const describeFacts = (facts: ElementFacts): string =>
  [...facts.values()]
    .map(({ predicate, value }) => `${value ? "" : "not "}${predicate.kind}(${predicate.name}${predicate.value === undefined ? "" : `=${predicate.value}`})`)
    .join(", ")

const typeFacts = (name: string, value: boolean): ElementFacts => assignFact(new Map(), { kind: "tag", name }, value)!

/** In an HTML document a typed body parent leaves no intermediate ancestor except body itself. */
export const directBodyChild = (selector: Selector): boolean => {
  const parent = selector.compounds.at(-2)
  if (parent === undefined || selector.combinators.at(-1) !== "child") return false
  const nonBody = typeFacts("body", false)
  return evaluate(parent.formula, (predicate) => impliedValue(nonBody, predicate)).value === false
}

export const mayMatchType = (selector: Selector, name: string): boolean => {
  const facts = typeFacts(name, true)
  return selectorAncestryFeasible(selector) !== false && evaluate(selector.compounds.at(-1)!.formula, (predicate) => impliedValue(facts, predicate)).value !== false
}

export const ROOT_SELECTOR = compileSelector({ text: ":root", components: [{ type: "pseudo-class", kind: "root" }], specificity: [0, 1, 0] })

export interface DocumentInteraction {
  readonly hovered?: DocumentElement
  readonly pressed?: DocumentElement
  readonly focusVisible?: boolean
}

const foreignNamespaces: Readonly<Record<string, string>> = { svg: "http://www.w3.org/2000/svg", math: "http://www.w3.org/1998/Math/MathML" }

/** The HTML parser gives each element one of three namespaces. HTML content returns inside `foreignObject`. */
const elementNamespace = (node: DocumentElement): string => {
  for (let current: DocumentElement | undefined = node; current !== undefined; current = current.parent) {
    if (current !== node && current.tag.toLowerCase() === "foreignobject") break
    const found = foreignNamespaces[current.tag]
    if (found !== undefined) return found
  }
  return htmlNamespace
}

const documentAtom = (node: DocumentElement, focused: DocumentElement | undefined, interaction: DocumentInteraction, predicate: Atom): Truth => {
  if (predicate.kind === "tag") return node.tag === predicate.name
  if (predicate.kind === "namespace") return elementNamespace(node) === predicate.name
  if (predicate.kind === "id") return node.attributes.get("id") === predicate.name
  if (predicate.kind === "class")
    return (
      node.attributes
        .get("class")
        ?.split(/[\t\n\f\r ]/)
        .includes(predicate.name) ?? false
    )
  if (predicate.kind === "attribute") return node.attributes.has(predicate.name)
  if (predicate.kind === "attr-value") {
    const value = node.attributes.get(predicate.name)
    return (predicate.folded === true ? value?.toLowerCase() : value) === predicate.value
  }
  if (predicate.siblingIndex !== undefined) {
    let index = 1
    for (let prior = node.previous; prior !== undefined; prior = prior.previous) if (!predicate.siblingIndex.ofType || prior.tag === node.tag) index++
    return matchesSiblingIndex(index, predicate.siblingIndex)
  }
  if (predicate.name === "focus") return node === focused
  if (predicate.name === "focus-visible") return node === focused && interaction.focusVisible !== false
  if (predicate.name === "focus-within") return focused !== undefined && within(node, focused)
  if (predicate.name === "first-child") return node.previous === undefined
  if (predicate.name === "last-child") return node.parent?.children.at(-1) === node
  if (predicate.name === "only-child") return node.parent?.children.length === 1
  if (predicate.name === "hover") return interaction.hovered !== undefined && within(node, interaction.hovered)
  if (predicate.name === "active") return interaction.pressed !== undefined && within(node, interaction.pressed)
  if (predicate.name === "direction:ltr" || predicate.name === "direction:rtl") {
    for (let current: DocumentElement | undefined = node; current !== undefined; current = current.parent) {
      const direction = current.attributes.get("dir")?.toLowerCase()
      if (direction === "auto" || current.tag === "bdi") return undefined
      if (direction === "ltr" || direction === "rtl") return predicate.name === `direction:${direction}`
    }
    return predicate.name === "direction:ltr"
  }
  return undefined
}

/** Match a selector in the given static keyboard-focus state. */
export const matchDocumentSelector = (selector: Selector, node: DocumentElement, focused?: DocumentElement, interaction: DocumentInteraction = {}): Match => {
  if (selector.pseudo?.(node) === false) return { value: false }
  const match = (part: number, current: DocumentElement): Match => {
    const self = evaluate(selector.compounds[part]!.formula, (predicate) => documentAtom(current, focused, interaction, predicate))
    if (self.value === false || part === 0) return self
    const relation = selector.combinators[part - 1]
    const start = relation === "child" || relation === "descendant" ? current.parent : current.previous
    if (start === undefined) return { value: false }
    if (relation === "child" || relation === "adjacent") {
      const preceding = match(part - 1, start)
      const value = andTruth([self.value, preceding.value])
      return value === undefined ? (self.value === undefined ? self : preceding) : { value }
    }
    const traces: Match[] = []
    for (let candidate: DocumentElement | undefined = start; candidate !== undefined; candidate = relation === "descendant" ? candidate.parent : candidate.previous) {
      traces.push(match(part - 1, candidate))
      if (traces.at(-1)?.value === true) break
    }
    const value = andTruth([self.value, orTruth(traces.map((trace) => trace.value))])
    return value === undefined ? (self.value === undefined ? self : traces.find((trace) => trace.value === undefined)!) : { value }
  }
  return match(selector.compounds.length - 1, node)
}
