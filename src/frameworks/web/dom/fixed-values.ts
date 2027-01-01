import type { Filter, Transform } from "lightningcss"
import { invalid, unknown, valueOf, type Reading } from "../../../extract/css/cascade"
import { cssText, isIdent, isSymbol, type CssToken } from "../../../extract/css/syntax"
import { typedValue } from "../../../lang/css/declaration"
import { typedNumbers } from "../../../lang/css/math"

export const transformProperties = ["transform", "translate", "rotate", "scale", "perspective"] as const
export const filterProperties = ["filter", "backdrop-filter"] as const
type Property = (typeof transformProperties)[number] | (typeof filterProperties)[number]

const negative = (value: unknown): boolean => typedNumbers(value).some((number) => number.value < 0)

/** lightningcss accepts a negative argument where CSS requires a nonnegative one. */
const outOfRange = (item: Filter | Transform): boolean => {
  if (item.type === "perspective") return negative(item.value)
  if (item.type === "drop-shadow") return negative(item.value.blur)
  return ["blur", "brightness", "contrast", "grayscale", "invert", "opacity", "saturate", "sepia"].includes(item.type) && negative((item as { readonly value: unknown }).value)
}

/** Report whether a valid value creates a containing block for fixed descendants. */
export const createsFixedBlock = (property: string, tokens: readonly CssToken[]): Reading<boolean> => {
  if (tokens.length === 1 && isIdent(tokens[0], "none")) return valueOf(false)
  const name = property as Property
  // lightningcss does not read perspective(none). It is valid, and like each other transform function it creates a block.
  const readable = tokens.map((token, index) =>
    isIdent(token, "none") && isSymbol(tokens[index - 1], "(") && isIdent(tokens[index - 2], "perspective") ? { ...token, text: "1px" } : token
  )
  const value = typedValue(name, cssText(readable))
  const functions = tokens.filter((token) => isSymbol(token, "(")).length
  const listed = name === "transform" || name === "filter" || name === "backdrop-filter"
  const computed = tokens.some((token, index) => token.kind === "ident" && isSymbol(tokens[index + 1], "(") && ["calc", "min", "max", "clamp"].includes(token.value.toLowerCase()))
  if (value === undefined) {
    // An unread function argument can still be valid CSS. A plain argument cannot.
    const depth = tokens.reduce(
      (state, token) => {
        const open = state.open + Number(isSymbol(token, "(")) - Number(isSymbol(token, ")"))
        return { open, most: Math.max(state.most, open) }
      },
      { open: 0, most: 0 }
    ).most
    return depth > (listed ? 1 : 0) ? unknown(`CSS '${property}' arguments need computed math or value substitution.`) : invalid
  }
  const items: readonly (Filter | Transform)[] = Array.isArray(value)
    ? (value as Transform[])
    : typeof value === "object" && "type" in value && value.type === "filters"
      ? value.value
      : []
  if (items.some(outOfRange) || (name === "perspective" && negative(value))) return computed ? unknown(`CSS '${property}' needs range clamping of computed math.`) : invalid
  return listed && (functions === 0 || items.length === 0) ? invalid : valueOf(true)
}
