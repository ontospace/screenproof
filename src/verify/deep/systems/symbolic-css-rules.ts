// Supported stylesheet rules, media conditions, and lengths as SMT terms.
import type { MediaCondition as TypedCondition, MediaFeatureComparison, MediaFeatureValue, MediaQuery, SelectorComponent } from "lightningcss"
import type { CalcFor_DimensionPercentageFor_LengthValue, CalcFor_Length, DimensionPercentageFor_LengthValue } from "lightningcss"
import { typedValue } from "../../../lang/css/declaration"
import { shortestSingle, singlePrecisionSafe } from "../../../lang/css/exact"
import { authoredNumbers, typedNumbers, type AuthoredNumbers } from "../../../lang/css/math"
import type { Specificity } from "../../../lang/css/specificity"
import { componentValues, cssText } from "../../../lang/css/tokens"
import { parseStylesheets, type CssSelector, type MediaCondition } from "../../../extract/css/syntax"

export interface SymbolicRule {
  readonly selector: CssSelector
  readonly root: boolean
  readonly order: number
  readonly conditions: readonly string[]
  readonly decls: ReadonlyMap<string, { readonly value: string; readonly important: boolean }>
}

export interface CssMatchNode {
  readonly tag: string
  readonly classes: readonly string[]
  readonly elemId?: string
}

export const specificityOf = (rule: SymbolicRule): Specificity => rule.selector.specificity

const isRoot = ({ components }: CssSelector): boolean => components.length === 1 && components[0]?.type === "pseudo-class" && components[0].kind === "root"

const supported = (component: SelectorComponent): boolean =>
  ["type", "universal", "class", "id"].includes(component.type) || (component.type === "combinator" && (component.value === "child" || component.value === "descendant"))

const simpleMatches = (component: SelectorComponent, node: CssMatchNode): boolean => {
  if (component.type === "type") return component.name.toLowerCase() === node.tag.toLowerCase()
  if (component.type === "class") return node.classes.includes(component.name)
  return component.type === "id" ? component.name === node.elemId : component.type === "universal"
}

/** Match a supported selector against one element and its ancestors, which are ordered from the root. */
export const selectorMatches = ({ components }: CssSelector, element: CssMatchNode, ancestors: readonly CssMatchNode[]): boolean => {
  const match = (end: number, node: CssMatchNode, parent: number): boolean => {
    let at = end
    for (let part = components[at]; part !== undefined && part.type !== "combinator"; part = components[--at]) if (!simpleMatches(part, node)) return false
    const relation = components[at]
    if (relation?.type !== "combinator") return true
    if (relation.value === "child") return parent >= 0 && match(at - 1, ancestors[parent]!, parent - 1)
    return ancestors.slice(0, parent + 1).some((ancestor, index) => match(at - 1, ancestor, index - 1))
  }
  return match(components.length - 1, element, ancestors.length - 1)
}

const operators: Readonly<Record<MediaFeatureComparison, string>> = { equal: "=", "greater-than": ">", "greater-than-equal": ">=", "less-than": "<", "less-than-equal": "<=" }
const flipped: Readonly<Record<MediaFeatureComparison, MediaFeatureComparison>> = {
  equal: "equal",
  "greater-than": "less-than",
  "greater-than-equal": "less-than-equal",
  "less-than": "greater-than",
  "less-than-equal": "greater-than-equal",
}

const mediaPixels = (value: MediaFeatureValue): string | undefined => {
  if (value.type !== "length" || value.value.type !== "value" || value.value.value.unit !== "px") return undefined
  const text = String(shortestSingle(value.value.value.value))
  return text.includes("e") || text.startsWith("-") ? undefined : text
}

/** Conjuncts of one media condition, or undefined when a feature has no viewport term. */
const conditionTerms = (condition: TypedCondition): readonly string[] | undefined => {
  if (condition.type === "operation") {
    const terms = condition.conditions.map(conditionTerms)
    if (terms.some((term) => term === undefined)) return undefined
    return condition.operator === "and" ? terms.flatMap((term) => term!) : [`(or ${terms.map((term) => conjunction(term!)).join(" ")})`]
  }
  if (condition.type === "not") {
    const term = conditionTerms(condition.value)
    return term === undefined ? undefined : [`(not ${conjunction(term)})`]
  }
  if (condition.type !== "feature") return undefined
  const feature = condition.value
  const axis = feature.name === "width" ? "vw" : feature.name === "height" ? "vh" : undefined
  const compare = (operator: MediaFeatureComparison, value: MediaFeatureValue): string | undefined => {
    const bound = mediaPixels(value)
    return axis === undefined || bound === undefined ? undefined : `(${operators[operator]} ${axis} ${bound})`
  }
  const terms =
    feature.type === "plain"
      ? [compare("equal", feature.value)]
      : feature.type === "range"
        ? [compare(feature.operator, feature.value)]
        : feature.type === "interval"
          ? [compare(flipped[feature.startOperator], feature.start), compare(feature.endOperator, feature.end)]
          : [undefined]
  return terms.every((term) => term !== undefined) ? terms : undefined
}

const conjunction = (terms: readonly string[]): string => (terms.length === 0 ? "true" : terms.length === 1 ? terms[0]! : `(and ${terms.join(" ")})`)

const queryTerms = (query: MediaQuery): readonly string[] | undefined => {
  const type = query.mediaType.toLowerCase()
  if (type !== "all" && type !== "screen") return undefined
  const terms = query.condition === undefined || query.condition === null ? [] : conditionTerms(query.condition)
  return query.qualifier === "not" ? (terms === undefined ? undefined : [`(not ${conjunction(terms)})`]) : terms
}

const mediaTerms = ({ text, queries, valid }: MediaCondition): readonly string[] | undefined => {
  if (!valid || !singlePrecisionSafe(text)) return undefined
  const terms = queries.map(queryTerms)
  if (terms.some((term) => term === undefined)) return undefined
  return terms.length < 2 ? (terms[0] ?? []) : [`(or ${terms.map((term) => conjunction(term!)).join(" ")})`]
}

/** Read the rules that the symbolic cascade supports, and name each construct that it does not. */
export const readSymbolicRules = (css: string): { readonly rules: readonly SymbolicRule[]; readonly unsupported: readonly string[] } => {
  const sheet = parseStylesheets([{ filePath: "input.css", source: css }])
  const unsupported = new Set(sheet.issues.map(({ message }) => message.replace(/\.$/, "")))
  const rules: SymbolicRule[] = []
  for (const rule of sheet.rules) {
    for (const { text } of rule.opaque) unsupported.add(text)
    if (rule.layer.length > 0) unsupported.add("@layer")
    const conditions = rule.media.flatMap((media) => {
      const terms = mediaTerms(media)
      if (terms === undefined) unsupported.add(`@media ${media.text}`)
      return terms ?? []
    })
    const decls = new Map<string, { value: string; important: boolean }>()
    for (const { property, value, important } of rule.declarations) if (important || !decls.get(property)?.important) decls.set(property, { value: cssText(value), important })
    for (const selector of rule.selector) {
      const root = isRoot(selector)
      if (root || selector.components.every(supported)) rules.push({ selector, root, order: rules.length, decls, conditions })
      else unsupported.add(selector.text)
    }
  }
  return { rules, unsupported: [...unsupported] }
}

type Math = CalcFor_DimensionPercentageFor_LengthValue | CalcFor_Length

const signed = (lexeme: string): string => {
  const magnitude = lexeme.replace(/^[+-]/, "").replace(/^\./, "0.")
  return lexeme.startsWith("-") ? `(- ${magnitude})` : magnitude
}

const dimension = (value: number, unit: string, numbers: AuthoredNumbers, basis: string): string | undefined => {
  if (value === 0) return "0.0"
  const lexeme = numbers.decimal(value, unit)
  if (lexeme === undefined || /e/i.test(lexeme)) return undefined
  const exact = signed(lexeme)
  if (unit === "px") return exact
  if (unit === "rem") return `(* ${exact} 16 fontScale)`
  return unit === "vw" || unit === "vh" || unit === "%" ? `(* (/ ${exact} 100) ${unit === "%" ? basis : unit})` : undefined
}

const lengthTerm = (length: DimensionPercentageFor_LengthValue, numbers: AuthoredNumbers, basis: string): string | undefined => {
  if (length.type === "dimension") return dimension(length.value.value, length.value.unit, numbers, basis)
  return length.type === "percentage" ? dimension(length.value, "%", numbers, basis) : mathTerm(length.value, numbers, basis)
}

const mathTerm = (math: Math, numbers: AuthoredNumbers, basis: string): string | undefined => {
  const fold = (items: readonly Math[], combine: (a: string, b: string) => string): string | undefined => {
    const terms = items.map((item) => mathTerm(item, numbers, basis))
    return terms.every((term) => term !== undefined) && terms.length > 0 ? terms.reduce(combine) : undefined
  }
  if (math.type === "value") return "type" in math.value ? lengthTerm(math.value as DimensionPercentageFor_LengthValue, numbers, basis) : undefined
  if (math.type === "sum") return fold(math.value, (a, b) => `(+ ${a} ${b})`)
  if (math.type === "product") {
    const factor = numbers.decimal(math.value[0], "")
    const operand = mathTerm(math.value[1], numbers, basis)
    return factor === undefined || /e/i.test(factor) || operand === undefined ? undefined : `(* ${signed(factor)} ${operand})`
  }
  if (math.type !== "function") return undefined
  const call = math.value
  if (call.type === "calc") return mathTerm(call.value, numbers, basis)
  if (call.type === "min") return fold(call.value, (a, b) => `(ite (<= ${a} ${b}) ${a} ${b})`)
  if (call.type === "max") return fold(call.value, (a, b) => `(ite (>= ${a} ${b}) ${a} ${b})`)
  if (call.type !== "clamp") return undefined
  const [low, center, high] = call.value.map((item) => mathTerm(item, numbers, basis))
  if (low === undefined || center === undefined || high === undefined) return undefined
  return `(ite (or (< ${center} ${low}) (< ${high} ${low})) ${low} (ite (> ${center} ${high}) ${high} ${center}))`
}

/** Lower a length to a linear real term. Tailwind arbitrary values write spaces as underscores. */
export const lengthToSmt = (raw: string | undefined, percentageBasis = "vw"): string | undefined => {
  const text = raw?.trim().replaceAll("_", " ")
  const typed = text === undefined ? undefined : typedValue("margin-left", text)
  const tokens = text === undefined ? undefined : componentValues(text)
  if (typed?.type !== "length-percentage" || tokens === undefined) return undefined
  return lengthTerm(typed.value, authoredNumbers(tokens, typedNumbers(typed.value)), percentageBasis)
}

export const parseSmtReal = (model: string | undefined, name: string): number | undefined => {
  const m = model ? new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Real\\s+([^)]*(?:\\([^)]*\\)[^)]*)*)\\)`).exec(model) : null
  if (!m || m[1] === undefined) return undefined
  const e = m[1].trim()
  const divM = /^\(\/\s+(-?\d+(?:\.\d+)?|\(-\s+\d+(?:\.\d+)?\))\s+(\d+(?:\.\d+)?)\)$/.exec(e)
  if (divM && divM[1] !== undefined) {
    const rawNum = divM[1]
    const num = rawNum.startsWith("(-") ? -Number(rawNum.replace(/[^\d.]/g, "")) : Number(rawNum)
    return num / Number(divM[2])
  }
  const negM = /^\(-\s+(\d+(?:\.\d+)?)\)$/.exec(e)
  const val = negM ? -Number(negM[1]) : Number(e)
  return Number.isFinite(val) ? val : undefined
}
