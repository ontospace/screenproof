import { within, type DocumentElement } from "./document"
import { matchesSiblingIndex, parseSiblingIndex, type SiblingIndex } from "./nth-selector"
import { andTruth, negateTruth, orTruth, type Truth } from "./media"
import { cssText, isIdent, isSymbol, matchingEnd, splitCss, tokenizeCss, trimCss, type CssToken } from "./syntax"

export type Specificity = readonly [number, number, number]
export const compareSpecificity = (a: Specificity, b: Specificity): number => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]

const zero: Specificity = [0, 0, 0]
const addSpecificity = (a: Specificity, b: Specificity): Specificity => [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
const maxSpecificity = (items: readonly Specificity[]): Specificity => items.reduce((best, item) => (compareSpecificity(item, best) > 0 ? item : best), zero)

type Atom = { readonly kind: "tag" | "class" | "id" | "attribute" | "attr-value" | "state"; readonly name: string; readonly value?: string; readonly siblingIndex?: SiblingIndex }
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

const atom = (predicate: Atom): Formula => ({ kind: "atom", predicate })
const opaque = (tokens: readonly CssToken[]): Formula => ({ kind: "opaque", text: cssText(tokens) })

const attributeFormula = (raw: readonly CssToken[]): Formula => {
  const tokens = raw.filter((token) => token.kind !== "space")
  const nameToken = tokens[0]
  if (nameToken?.kind !== "ident") return opaque(raw)
  const name = nameToken.value.toLowerCase()
  if (tokens.length === 1) return atom({ kind: "attribute", name })
  const value = tokens.at(-1)
  if (value?.kind !== "ident" && value?.kind !== "string") return opaque(raw)
  if (name === "class" && tokens.length === 4 && isSymbol(tokens[1], "~") && isSymbol(tokens[2], "=") && !/[\t\n\f\r ]/.test(value.value))
    return atom({ kind: "class", name: value.value })
  if (tokens.length !== 3 || !isSymbol(tokens[1], "=")) return opaque(raw)
  if (name === "id") return atom({ kind: "id", name: value.value })
  // HTML enumerated attributes can have case-insensitive values. Data and ARIA attributes use exact comparisons.
  if (name.startsWith("data-") || name.startsWith("aria-") || name === "role" || name === "dir")
    return atom({ kind: "attr-value", name, value: name === "dir" ? value.value.toLowerCase() : value.value })
  return opaque(raw)
}

const dynamicStates = new Set(["hover", "active", "focus", "focus-visible", "focus-within", "first-child", "last-child", "only-child"])

const parseCompound = (tokens: readonly CssToken[], depth: number): Compound => {
  let specificity = zero
  const terms: Formula[] = []
  let index = 0
  const typeSelector = tokens[0]
  if (isSymbol(typeSelector, "*")) index += 1
  else if (typeSelector?.kind === "ident") {
    terms.push(atom({ kind: "tag", name: typeSelector.value.toLowerCase() }))
    specificity = [0, 0, 1]
    index += 1
  }
  while (index < tokens.length) {
    const token = tokens[index]!
    const next = tokens[index + 1]
    if (isSymbol(token, ".") || isSymbol(token, "#")) {
      if (next?.kind !== "ident" || (isSymbol(token, "#") && next.gap === true)) {
        terms.push(opaque(tokens.slice(index)))
        break
      }
      const isClass = token.value === "."
      terms.push(atom({ kind: isClass ? "class" : "id", name: next.value }))
      specificity = addSpecificity(specificity, isClass ? [0, 1, 0] : [1, 0, 0])
      index += 2
    } else if (isSymbol(token, "[")) {
      const end = matchingEnd(tokens, index)
      if (end < 0) {
        terms.push(opaque(tokens.slice(index)))
        break
      }
      terms.push(attributeFormula(tokens.slice(index + 1, end)))
      specificity = addSpecificity(specificity, [0, 1, 0])
      index = end + 1
    } else if (isSymbol(token, ":") && next?.kind === "ident") {
      const name = next.value.toLowerCase()
      if (tokens[index + 2]?.gap !== true && isSymbol(tokens[index + 2], "(")) {
        const end = matchingEnd(tokens, index + 2)
        if (end < 0) {
          terms.push(opaque(tokens.slice(index)))
          break
        }
        const argument = trimCss(tokens.slice(index + 3, end))
        if ((name === "is" || name === "not" || name === "where") && depth < 12) {
          const options = parseSelectorList(tokens.slice(index + 3, end), depth + 1)
          if (options.every((option) => option.compounds.length === 1)) {
            const any = { kind: "or" as const, terms: options.map((option) => option.compounds[0]!.formula) }
            terms.push(name === "not" ? { kind: "not", term: any } : any)
          } else terms.push(opaque(tokens.slice(index, end + 1)))
          if (name !== "where") specificity = addSpecificity(specificity, maxSpecificity(options.map((option) => option.specificity)))
        } else if (name === "nth-child" || name === "nth-of-type") {
          const siblingIndex = parseSiblingIndex(argument, name === "nth-of-type")
          terms.push(siblingIndex === undefined ? opaque(tokens.slice(index, end + 1)) : atom({ kind: "state", name, siblingIndex }))
          specificity = addSpecificity(specificity, [0, 1, 0])
        } else if (name === "dir" && argument.length === 1 && (isIdent(argument[0], "ltr") || isIdent(argument[0], "rtl"))) {
          terms.push(atom({ kind: "state", name: `direction:${argument[0]!.value.toLowerCase()}` }))
          specificity = addSpecificity(specificity, [0, 1, 0])
        } else {
          terms.push(opaque(tokens.slice(index, end + 1)))
          specificity = addSpecificity(specificity, [0, 1, 0])
        }
        index = end + 1
      } else {
        if (isIdent(next, "root")) terms.push(atom({ kind: "tag", name: "html" }))
        else if (dynamicStates.has(name)) terms.push(atom({ kind: "state", name }))
        else terms.push(opaque(tokens.slice(index, index + 2)))
        specificity = addSpecificity(specificity, [0, 1, 0])
        index += 2
      }
    } else {
      terms.push(opaque(tokens.slice(index)))
      break
    }
  }
  if (tokens.length === 0) terms.push(opaque(tokens))
  return { formula: { kind: "and", terms }, specificity, canonical: JSON.stringify(terms) }
}

const compileSelector = (tokens: readonly CssToken[], depth: number): Selector => {
  const parts: Compound[] = []
  const combinators: Selector["combinators"][number][] = []
  let start = 0
  let i = 0
  while (i < tokens.length) {
    const token = tokens[i]!
    if (isSymbol(token, "[") || isSymbol(token, "(")) {
      const end = matchingEnd(tokens, i)
      if (end < 0) break
      i = end + 1
      continue
    }
    if (token.kind !== "space" && ![">", "+", "~"].some((symbol) => isSymbol(token, symbol))) {
      i += 1
      continue
    }
    parts.push(parseCompound(tokens.slice(start, i), depth))
    while (tokens[i]?.kind === "space") i += 1
    const op = tokens[i]
    if (isSymbol(op, ">") || isSymbol(op, "+") || isSymbol(op, "~")) {
      combinators.push(isSymbol(op, ">") ? "child" : isSymbol(op, "+") ? "adjacent" : "subsequent")
      i += 1
    } else combinators.push("descendant")
    while (tokens[i]?.kind === "space") i += 1
    start = i
  }
  parts.push(parseCompound(tokens.slice(start), depth))
  return { text: cssText(tokens), specificity: parts.reduce((sum, part) => addSpecificity(sum, part.specificity), zero), compounds: parts, combinators }
}

export const parseSelectorList = (tokens: readonly CssToken[], depth = 0): Selector[] =>
  splitCss(tokens, (token) => isSymbol(token, ",")).map((branch) => compileSelector(branch, depth))

export const selectorSpecificity = (selector: string): Specificity => maxSpecificity(parseSelectorList(tokenizeCss(selector)).map((item) => item.specificity))

const keyOf = ({ kind, name, value, siblingIndex }: Atom): string => JSON.stringify([kind, name, value, siblingIndex])

const impliedValue = (facts: ElementFacts, test: Atom): Truth => {
  const exact = facts.get(keyOf(test))
  if (exact !== undefined) return exact.value
  for (const { predicate, value } of facts.values()) {
    if (test.kind === "state" && predicate.kind === "state" && test.name.startsWith("direction:") && predicate.name.startsWith("direction:")) return !value
    if (value) {
      if ((test.kind === "id" || test.kind === "tag") && predicate.kind === test.kind) return false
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

export const ROOT_SELECTOR = compileSelector(trimCss(tokenizeCss(":root")), 0)

export interface DocumentInteraction {
  readonly hovered?: DocumentElement
  readonly pressed?: DocumentElement
  readonly focusVisible?: boolean
}

const documentAtom = (node: DocumentElement, focused: DocumentElement | undefined, interaction: DocumentInteraction, predicate: Atom): Truth => {
  if (predicate.kind === "tag") return node.tag === predicate.name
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
    return (predicate.name === "dir" ? value?.toLowerCase() : value) === predicate.value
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
