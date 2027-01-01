// The author cascade with symbolic conditions: which declaration wins on an element, in which environments.
import { lexer } from "css-tree"
import type { CssSheet, StyleEntry } from "../../extract/css-rules/model"
import { typedValue, type PropertyName } from "../../lang/css/declaration"
import type { CssSelector } from "../../lang/css/model"
import { compareSpecificity } from "../../lang/css/specificity"
import { cssText, isIdent, isSymbol, type CssToken } from "../../lang/css/tokens"
import { both, negate, type Environment } from "./environment"
import { covers, indexKey, subjectKeys } from "./selectors"

const sides = (name: string, suffix = ""): readonly string[] => ["top", "right", "bottom", "left"].map((side) => `${name}-${side}${suffix}`)

/** Shorthands that reset these longhands. Logical longhands are absent because they depend on the writing mode. */
const shorthands: Readonly<Record<string, readonly string[]>> = {
  margin: sides("margin"),
  padding: sides("padding"),
  inset: ["top", "right", "bottom", "left"],
  "border-width": sides("border", "-width"),
  "border-style": sides("border", "-style"),
  "border-color": sides("border", "-color"),
  border: ["border-width", "border-style", "border-color", "border-image", ...sides("border"), ...["-width", "-style", "-color"].flatMap((part) => sides("border", part))],
  ...Object.fromEntries(sides("border").map((side) => [side, [`${side}-width`, `${side}-style`, `${side}-color`]])),
  "border-radius": ["border-top-left-radius", "border-top-right-radius", "border-bottom-right-radius", "border-bottom-left-radius"],
  outline: ["outline-color", "outline-style", "outline-width"],
  background: [
    "background-color",
    "background-image",
    "background-position",
    "background-size",
    "background-repeat",
    "background-origin",
    "background-clip",
    "background-attachment",
  ],
  font: ["font-family", "font-size", "font-stretch", "font-style", "font-variant", "font-weight", "line-height"],
  flex: ["flex-grow", "flex-shrink", "flex-basis"],
  "flex-flow": ["flex-direction", "flex-wrap"],
  gap: ["row-gap", "column-gap"],
  overflow: ["overflow-x", "overflow-y"],
  "list-style": ["list-style-type", "list-style-position", "list-style-image"],
  transition: ["transition-property", "transition-duration", "transition-timing-function", "transition-delay"],
  animation: [
    "animation-name",
    "animation-duration",
    "animation-timing-function",
    "animation-delay",
    "animation-iteration-count",
    "animation-direction",
    "animation-fill-mode",
    "animation-play-state",
  ],
}

const resetBy = new Map<string, string[]>()
for (const [shorthand, longhands] of Object.entries(shorthands)) for (const longhand of longhands) resetBy.set(longhand, [...(resetBy.get(longhand) ?? []), shorthand])

/** The property and the shorthands that set it completely. */
export const settersOf = (property: string): readonly string[] => [property, ...(resetBy.get(property) ?? [])]

const wide = new Set(["initial", "inherit", "unset", "revert", "revert-layer"])
export const wideKeyword = (tokens: readonly CssToken[]): string | undefined => {
  const word = tokens.length === 1 && tokens[0]?.kind === "ident" ? tokens[0].value.toLowerCase() : undefined
  return word !== undefined && wide.has(word) ? word : undefined
}

const usesVariable = (tokens: readonly CssToken[]): boolean => tokens.some((token, index) => (isIdent(token, "var") || isIdent(token, "env")) && isSymbol(tokens[index + 1], "("))

/** A browser keeps this declaration when it parses the stylesheet. */
export const isValidDeclaration = (property: string, value: readonly CssToken[]): boolean => {
  if (property.startsWith("--") || usesVariable(value) || wideKeyword(value) !== undefined) return true
  const text = cssText(value)
  return typedValue(property as PropertyName, text) !== undefined || lexer.matchProperty(property, text).error === null
}

const compareLayers = (a: readonly number[], b: readonly number[]): number => {
  for (let i = 0; i < Math.max(a.length, b.length); i += 1) {
    // Declarations directly in a layer come after its sublayers.
    const difference = (a[i] ?? Number.MAX_SAFE_INTEGER) - (b[i] ?? Number.MAX_SAFE_INTEGER)
    if (difference !== 0) return difference
  }
  return 0
}

export const sameLayer = (a: StyleEntry, b: StyleEntry): boolean => compareLayers(a.rule.layer, b.rule.layer) === 0

/** Only the names of sibling layers have an order that an earlier stylesheet can set. A layer and its parent, or no layer, have a fixed order. */
export const hasFixedLayerOrder = (a: StyleEntry, b: StyleEntry): boolean => {
  const at = a.rule.layer.findIndex((id, index) => id !== b.rule.layer[index])
  return at < 0 || b.rule.layer[at] === undefined
}

/** Positive when `a` wins over `b` on an element that both match. Importance inverts the order of the layers. */
export const comparePriority = (a: StyleEntry, b: StyleEntry): number => {
  const important = Number(a.declaration.important) - Number(b.declaration.important)
  if (important !== 0) return important
  const layer = compareLayers(a.rule.layer, b.rule.layer) * (a.declaration.important ? -1 : 1)
  return layer || compareSpecificity(a.selector.specificity, b.selector.specificity) || a.declaration.order - b.declaration.order
}

/** `@scope` adds proximity, and `@starting-style` is a separate style. Rules that the parsers read differently have no exact declarations. */
export const isOrdinary = (entry: StyleEntry): boolean => entry.conditions.every((condition) => condition.kind !== "opaque" || condition.text.startsWith("@media"))

/** The entries of one sheet, indexed by property and by one required selector component. */
export class SheetIndex {
  readonly #entries = new Map<string, Map<string, StyleEntry[]>>()

  constructor(readonly sheet: CssSheet) {
    for (const entry of sheet.entries) {
      const { property } = entry.declaration
      const group = this.#entries.get(property) ?? new Map<string, StyleEntry[]>()
      this.#entries.set(property, group)
      const key = indexKey(entry.selector.components) ?? ""
      const list = group.get(key) ?? []
      group.set(key, list)
      list.push(entry)
    }
  }

  all(property: string): readonly StyleEntry[] {
    return settersOf(property).flatMap((name) => [...(this.#entries.get(name)?.values() ?? [])].flat())
  }

  /** The valid declarations that set `property` on every element of `selector`, with the strongest first. */
  matching(property: string, selector: CssSelector): readonly StyleEntry[] {
    const keys = ["", ...subjectKeys(selector.components)]
    const best = new Map<number, StyleEntry>()
    for (const name of settersOf(property))
      for (const key of keys)
        for (const entry of this.#entries.get(name)?.get(key) ?? []) {
          const { declaration } = entry
          if (!covers(entry.selector.components, selector.components) || !isOrdinary(entry) || !isValidDeclaration(declaration.property, declaration.value)) continue
          const known = best.get(declaration.order)
          if (known === undefined || comparePriority(entry, known) > 0) best.set(declaration.order, entry)
        }
    return [...best.values()].sort((a, b) => comparePriority(b, a))
  }
}

export interface Winner {
  readonly entry: StyleEntry
  /** The environments in which this declaration wins among the declarations that surely match. */
  readonly when: string
}

/** The possible winners for a property on an element that matches only `selector`. */
export const winners = (index: SheetIndex, property: string, selector: CssSelector, environment: Environment): readonly Winner[] => {
  const stronger: string[] = []
  return index.matching(property, selector).map((entry) => {
    const applies = environment.applies(entry.conditions)
    const when = both([applies, ...stronger.map(negate)])
    stronger.push(applies)
    return { entry, when }
  })
}
