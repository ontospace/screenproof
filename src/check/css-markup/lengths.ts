// Typed CSS lengths as linear terms over the viewport.
import { typedValue, type PropertyName } from "../../lang/css/declaration"
import { cssText, type CssToken } from "../../lang/css/tokens"
import { decimal } from "../css/environment"
import type { Chain } from "./ancestry"
import { and, everywhere, never, or } from "./match"
import type { OpenCase, StyleQuery } from "./style"

export interface Sizes {
  readonly cases: readonly { readonly when: string; readonly term: string }[]
  /** The property has its initial value, or a keyword such as `auto`. */
  readonly automatic: string
  readonly open: readonly OpenCase[]
}

export interface Units {
  readonly width: string
  readonly height: string
  readonly em?: string
  readonly rem?: string
}

const factors: Readonly<Record<string, string>> = { px: "1.0", in: "96.0", cm: "(/ 9600.0 254.0)", mm: "(/ 960.0 254.0)", q: "(/ 240.0 254.0)", pt: "(/ 96.0 72.0)", pc: "16.0" }

interface Typed {
  readonly type?: string
  readonly value?: unknown
}

const smaller = (a: string, b: string): string => `(ite (<= ${a} ${b}) ${a} ${b})`
const larger = (a: string, b: string): string => `(ite (>= ${a} ${b}) ${a} ${b})`

/** The term of a typed length or calculation. Undefined when it needs layout, such as a percentage. */
export const lengthTerm = (input: unknown, units: Units): string | undefined => {
  if (typeof input !== "object" || input === null) return undefined
  const { type, value } = input as Typed
  const each = (items: unknown, join: (a: string, b: string) => string): string | undefined => {
    const terms = Array.isArray(items) ? items.map((item) => lengthTerm(item, units)) : []
    return terms.length > 0 && terms.every((term) => term !== undefined) ? terms.reduce(join) : undefined
  }
  if (type === "dimension") {
    const { unit, value: amount } = value as { readonly unit: string; readonly value: number }
    const number = decimal(amount)
    const base =
      unit === "vw" || unit === "dvw" || unit === "svw" || unit === "lvw"
        ? `(/ ${units.width} 100.0)`
        : unit === "vh" || unit === "dvh" || unit === "svh" || unit === "lvh"
          ? `(/ ${units.height} 100.0)`
          : unit === "em"
            ? units.em
            : unit === "rem"
              ? units.rem
              : factors[unit]
    return number === undefined || base === undefined ? undefined : `(* ${number} ${base})`
  }
  if (type === "sum") return each(value, (a, b) => `(+ ${a} ${b})`)
  if (type === "product" && Array.isArray(value)) {
    const factor = decimal(Number(value[0]))
    const term = lengthTerm(value[1], units)
    return factor === undefined || term === undefined ? undefined : `(* ${factor} ${term})`
  }
  if (type === "min") return each(value, smaller)
  if (type === "max") return each(value, larger)
  if (type === "clamp" && Array.isArray(value)) {
    const [low, middle, high] = value.map((item) => lengthTerm(item, units))
    return low === undefined || middle === undefined || high === undefined ? undefined : larger(low, smaller(middle, high))
  }
  return ["length-percentage", "length", "value", "calc", "function"].includes(type ?? "") ? lengthTerm(value, units) : undefined
}

const absoluteSizes: Readonly<Record<string, string>> = {
  "xx-small": "9.0",
  "x-small": "10.0",
  small: "13.0",
  medium: "16.0",
  large: "18.0",
  "x-large": "24.0",
  "xx-large": "32.0",
}

export const viewportUnits = (query: StyleQuery): Units => ({ width: query.environment.viewport("width"), height: query.environment.viewport("height") })

/** The font size of an element in pixels, for a browser with the default size of 16px. */
export const fontSizes = (query: StyleQuery, chain: Chain, at = 0, depth = 0): Sizes => {
  const own = query.value(chain, at, "font-size", true)
  const cases: { when: string; term: string }[] = [...(own.unset === never ? [] : [{ when: own.unset, term: "16.0" }])]
  const open: OpenCase[] = [...own.open]
  for (const { when, property, tokens, entry } of own.cases) {
    const text = cssText(tokens)
    const typed = property === "font" ? typedValue("font", text)?.size : typedValue("font-size", text)
    if (typed?.type === "absolute" && absoluteSizes[typed.value] !== undefined) {
      cases.push({ when, term: absoluteSizes[typed.value]! })
      continue
    }
    const plain = lengthTerm(typed, viewportUnits(query))
    if (plain !== undefined) {
      cases.push({ when, term: plain })
      continue
    }
    const rem = depth > 3 ? undefined : rootFont(query, chain, depth + 1)
    const withRoot = rem === undefined ? undefined : lengthTerm(typed, { ...viewportUnits(query), rem })
    if (withRoot === undefined)
      open.push({ when, reason: `the font size '${text}'${entry === undefined ? "" : ` at ${entry.declaration.file}:${entry.declaration.line}`} depends on other sizes` })
    else cases.push({ when, term: withRoot })
  }
  return { cases, automatic: never, open }
}

/** The font size of the root element, when it is one value in every environment. */
export const rootFont = (query: StyleQuery, chain: Chain, depth = 0): string | undefined => {
  const last = chain.at(-1)!
  const root: Chain = last === "open" ? [{ ...htmlRoot, file: (chain[0] as { readonly file: string }).file }] : [last]
  const own = query.declared(root, 0, "font-size")
  if (own.cases.length === 0 && own.open.length === 0) return "16.0"
  const [only] = own.cases
  if (own.open.length > 0 || own.cases.length !== 1 || only!.when !== everywhere || depth > 3) return undefined
  const typed = typedValue("font-size", cssText(only!.tokens))
  if (typed?.type === "length" && typed.value.type === "percentage") {
    const share = decimal(typed.value.value)
    return share === undefined ? undefined : `(* ${share} 16.0)`
  }
  return lengthTerm(typed, { ...viewportUnits(query), em: "16.0", rem: "16.0" })
}

const htmlRoot = {
  line: 1,
  tag: "html",
  kind: "host" as const,
  owner: "",
  classes: { parts: [] },
  attributes: new Map<string, string | undefined>(),
  spread: false,
  events: new Set<string>(),
  inline: new Map<string, string>(),
  children: [],
  text: "none" as const,
}

type Side = "top" | "right" | "bottom" | "left"
const sideOf = (property: string): Side | undefined => (["top", "right", "bottom", "left"] as const).find((side) => property.split("-").includes(side))

/** The typed part of a longhand inside the value of its shorthand. */
const partOf = (property: string, setter: string, text: string): unknown => {
  if (property === setter) return typedValue(property as PropertyName, text)
  const side = sideOf(property)
  if ((setter === "padding" || setter === "margin" || setter === "inset" || setter === "border-width") && side !== undefined)
    return (typedValue(setter, text) as Readonly<Record<Side, unknown>> | undefined)?.[side]
  if (setter === "gap") return typedValue("gap", text)?.[property === "row-gap" ? "row" : "column"]
  if (setter.startsWith("border")) return (typedValue(setter as "border", text) as { readonly width?: unknown } | undefined)?.width
  return undefined
}

const keywords = new Set(["auto", "none", "normal"])
const lineWidths: Readonly<Record<string, string>> = { thin: "1.0", medium: "3.0", thick: "5.0" }

/** A box size such as `height` or `padding-top`. */
export const sizes = (query: StyleQuery, chain: Chain, at: number, property: string): Sizes => {
  const own = query.value(chain, at, property)
  const cases: { when: string; term: string }[] = []
  const open: OpenCase[] = [...own.open]
  const automatic = [own.unset]
  for (const { when, property: setter, tokens } of own.cases) {
    const text = cssText(tokens)
    const typed = partOf(property, setter, text) as Typed | undefined
    if (keywords.has(text.toLowerCase()) || keywords.has(typed?.type ?? "")) {
      automatic.push(when)
      continue
    }
    const named = property.endsWith("-width") ? lineWidths[typed?.type ?? ""] : undefined
    const units = viewportUnits(query)
    const plain = named ?? lengthTerm(typed, units)
    if (plain !== undefined) {
      cases.push({ when, term: plain })
      continue
    }
    const rem = rootFont(query, chain)
    const withRoot = rem === undefined ? undefined : lengthTerm(typed, { ...units, rem })
    if (withRoot !== undefined) {
      cases.push({ when, term: withRoot })
      continue
    }
    const fonts = fontSizes(query, chain, at)
    const terms = fonts.cases.map((font) => ({ when: and([when, font.when]), term: lengthTerm(typed, { ...units, em: font.term, ...(rem === undefined ? {} : { rem }) }) }))
    if (terms.length > 0 && terms.every(({ term }) => term !== undefined)) {
      cases.push(...terms.map((item) => ({ when: item.when, term: item.term! })))
      open.push(...fonts.open.map((item) => ({ when: and([when, item.when]), reason: item.reason })))
    } else open.push({ when, reason: `'${property}: ${text}' needs the layout of the page` })
  }
  return { cases, automatic: or(automatic), open }
}
