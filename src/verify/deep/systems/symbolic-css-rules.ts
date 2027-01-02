// Supported stylesheet rules, media conditions, and lengths as SMT terms.
import type {
  MediaCondition as TypedCondition,
  MediaFeatureComparison,
  MediaFeatureValue,
  MediaQuery,
  CalcFor_DimensionPercentageFor_LengthValue,
  CalcFor_Length,
  SelectorComponent,
  DimensionPercentageFor_LengthValue,
} from "lightningcss"
import { typedValue } from "../../../lang/css/declaration"
import { shortestSingle, singlePrecisionSafe } from "../../../lang/css/exact"
import { authoredNumbers, typedNumbers, type AuthoredNumbers } from "../../../lang/css/math"
import type { Specificity } from "../../../lang/css/specificity"
import { componentValues, cssText, trimCss, type CssToken } from "../../../lang/css/tokens"
import type { RegisteredProperty, StyleRule } from "../../../lang/css/model"
import { compareLayer } from "../../../extract/css/cascade"
import { isModeledProperty } from "./symbolic-css-style"
import { supportedSelector } from "./symbolic-css-match"
import { parseStylesheets, type CssSelector, type MediaCondition } from "../../../extract/css/syntax"

export interface SymbolicRule {
  readonly selector: CssSelector
  readonly order: number
  readonly layer: readonly number[]
  readonly conditions: readonly string[]
  /** A condition that the source does not decide. The rule can apply or not. */
  readonly uncertain?: string
  readonly decls: ReadonlyMap<string, { readonly value: string; readonly important: boolean }>
}

export const specificityOf = (rule: SymbolicRule): Specificity => rule.selector.specificity

const operators: Readonly<Record<MediaFeatureComparison, string>> = { equal: "=", "greater-than": ">", "greater-than-equal": ">=", "less-than": "<", "less-than-equal": "<=" }
const flipped: Readonly<Record<MediaFeatureComparison, MediaFeatureComparison>> = {
  equal: "equal",
  "greater-than": "less-than",
  "greater-than-equal": "less-than-equal",
  "less-than": "greater-than",
  "less-than-equal": "greater-than-equal",
}

const mediaPixels = (value: MediaFeatureValue): string | undefined => {
  if (value.type !== "length" || value.value.type !== "value") return undefined
  const { unit } = value.value.value
  if (unit !== "px" && unit !== "rem" && unit !== "em") return undefined
  const text = String(shortestSingle(value.value.value.value))
  if (text.includes("e") || text.startsWith("-")) return undefined
  // Font-relative units in a media query use the font size that the user selects, and no stylesheet value.
  return unit === "px" ? text : `(* ${text} 16 fontScale)`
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

const sameWord = (value: readonly CssToken[], word: string): boolean => cssText(trimCss(value)).toLowerCase() === word

const classesOf = (components: readonly SelectorComponent[]): readonly string[] =>
  components.flatMap((part) =>
    part.type === "class" ? [part.name] : "selectors" in part && Array.isArray(part.selectors) ? (part.selectors as SelectorComponent[][]).flatMap(classesOf) : []
  )

export interface SymbolicSheet {
  readonly rules: readonly SymbolicRule[]
  readonly unsupported: readonly string[]
  /** Every class that a selector names, also in a rule that changes no modeled property. */
  readonly classes: ReadonlySet<string>
  readonly registered: ReadonlyMap<string, RegisteredProperty>
}

/** Read the rules that the symbolic cascade supports, and name each construct that it does not. */
export const readSymbolicRules = (css: string): SymbolicSheet => {
  const sheet = parseStylesheets([{ filePath: "input.css", source: css }])
  const registered = sheet.registeredProperties
  const unsupported = new Set(sheet.issues.map(({ message }) => message.replace(/\.$/, "")))
  const classes = new Set(sheet.rules.flatMap(({ selector }) => selector.flatMap(({ components }) => classesOf(components))))
  const rules: SymbolicRule[] = []
  /** A fallback for browsers without @property repeats the initial value below every other declaration. */
  const repeatsInitial = (rule: StyleRule): boolean =>
    rule.declarations.every(({ property, value, important }) => {
      const entry = registered.get(property)
      const repeats = entry !== undefined && (sameWord(value, "initial") || (entry.initial !== undefined && cssText(trimCss(entry.initial)) === cssText(trimCss(value))))
      const lowest = sheet.rules.every(
        (other) =>
          other === rule ||
          !other.declarations.some((item) => item.property === property) ||
          compareLayer(rule, other, false) < 0 ||
          (other.opaque.length > 0 && compareLayer(rule, other, false) === 0)
      )
      return repeats && !important && lowest
    })
  for (const rule of sheet.rules) {
    const modeled = rule.declarations.filter(({ property }) => isModeledProperty(property))
    if (modeled.length === 0 || (rule.opaque.length > 0 && repeatsInitial(rule))) continue
    let uncertain = rule.opaque[0]?.text
    const conditions = rule.media.flatMap((media) => {
      const terms = mediaTerms(media)
      if (terms === undefined) uncertain ??= `@media ${media.text}`
      return terms ?? []
    })
    const decls = new Map<string, { value: string; important: boolean }>()
    for (const { property, value, important } of modeled) if (important || !decls.get(property)?.important) decls.set(property, { value: cssText(value), important })
    for (const selector of rule.selector) {
      // A pseudo-element is another box, and the tree holds only elements.
      if (selector.components.some(({ type }) => type === "pseudo-element")) continue
      if (supportedSelector(selector.components))
        rules.push({ selector, order: rules.length, layer: rule.layer, decls, conditions, ...(uncertain === undefined ? {} : { uncertain }) })
      else unsupported.add(selector.text)
    }
  }
  return { rules, unsupported: [...unsupported], classes, registered }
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
