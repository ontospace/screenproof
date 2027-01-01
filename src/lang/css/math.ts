// Exact decimals for the numbers inside a typed value. lightningcss folds constants in 32-bit arithmetic.
import type { CssToken } from "./tokens"

const mathFunctions = new Set(["calc", "min", "max", "clamp"])
/** Functions and constants whose results need not lie on the decimal grid of their operands. */
const irregularMath = new Set([
  "round",
  "mod",
  "rem",
  "sin",
  "cos",
  "tan",
  "asin",
  "acos",
  "atan",
  "atan2",
  "pow",
  "sqrt",
  "hypot",
  "log",
  "exp",
  "abs",
  "sign",
  "progress",
  "sibling-index",
  "sibling-count",
])
const constants = new Set(["e", "pi", "infinity", "-infinity", "nan"])
/** Folding converts within these groups, so mixed members leave the decimal grid. */
const convertible = [new Set(["px", "in", "cm", "mm", "q", "pt", "pc"]), new Set(["s", "ms"]), new Set(["deg", "grad", "rad", "turn"]), new Set(["dpi", "dpcm", "dppx", "x"])]

/** At most six digits and no exponent: one 32-bit float identifies the decimal. */
const fitsSingle = (lexeme: string): boolean => /^[\d.]+$/.test(lexeme.replace(/^[+-]/, "")) && lexeme.replace(/\D/g, "").replace(/^0+/, "").length <= 6

interface NumberTerm {
  readonly lexeme: string
  readonly unit: string
  readonly divisor: boolean
}

export interface AuthoredNumbers {
  /** The authored or exactly folded decimal of a typed number. Percentages use their authored amount. */
  readonly decimal: (value: number, unit: string) => string | undefined
}

const places = (lexeme: string): number => lexeme.split(".")[1]?.length ?? 0
const finiteReciprocals = new Set([1, 2, 4, 5, 8, 10, 16, 20, 25, 40, 50, 100])

/** Folding is exact when each operand and each intermediate result lies on one decimal
 * grid that is much coarser than the 32-bit rounding error. Then a folded value snaps
 * to its grid point. The result is undefined when that bound does not hold. */
const foldGrid = (terms: readonly NumberTerm[], product: boolean): number | undefined => {
  let decimals = 0
  let magnitude = 1
  for (const { lexeme, divisor } of terms) {
    if (!fitsSingle(lexeme)) return undefined
    const amount = Math.abs(Number(lexeme))
    if (divisor && !finiteReciprocals.has(amount)) return undefined
    const digits = places(divisor ? String(1 / amount) : lexeme)
    decimals = product ? decimals + digits : Math.max(decimals, digits)
    magnitude = product ? magnitude * Math.max(1, divisor ? 1 : amount) * 2 : magnitude + amount
  }
  const grid = 10 ** decimals
  return magnitude * grid <= 2 ** 18 * (product ? terms.length + 1 : 1) ? grid : undefined
}

const gridDecimal = (value: number, grid: number): string =>
  value
    .toFixed(Math.round(Math.log10(grid)))
    .replace(/(\.\d*?)0+$/, "$1")
    .replace(/\.$/, "")

/** Pair typed numbers with the authored numbers of the same component values. */
export const authoredNumbers = (tokens: readonly CssToken[], leaves?: readonly { readonly value: number; readonly unit: string }[]): AuthoredNumbers => {
  const terms: NumberTerm[] = []
  let math = false
  let product = false
  let readable = true
  const significant = tokens.filter((token) => token.kind !== "space")
  for (const [index, token] of significant.entries()) {
    const next = significant[index + 1]
    const previous = significant[index - 1]
    if (token.kind === "ident" && previous?.kind !== "number") {
      const name = token.value.toLowerCase()
      const call = next?.kind === "symbol" && next.value === "(" && next.gap !== true
      if (call && irregularMath.has(name)) readable = false
      math ||= call && (mathFunctions.has(name) || irregularMath.has(name))
      if (math && !call && constants.has(name)) readable = false
    }
    if (token.kind === "number") {
      const at = tokens.indexOf(token)
      const adjacent = tokens[at + 1]
      const unit = adjacent?.gap !== true && (adjacent?.kind === "ident" || adjacent?.value === "%") ? adjacent.value.toLowerCase() : ""
      terms.push({ lexeme: token.value, unit, divisor: math && previous?.value === "/" })
    }
    if (math && token.kind === "symbol" && (token.value === "*" || token.value === "/")) {
      product = true
      if (token.value === "/" && next?.kind !== "number") readable = false
    }
  }
  if (convertible.some((group) => new Set(terms.filter(({ unit }) => group.has(unit)).map(({ unit }) => unit)).size > 1)) readable = false
  const single = (term: NumberTerm): number => Math.fround(term.unit === "%" ? Math.fround(Number(term.lexeme)) / 100 : Number(term.lexeme))
  const authored = (value: number, unit: string): string | undefined => {
    const found = new Set(terms.filter((term) => term.unit === unit && Math.abs(single(term)) === Math.abs(Math.fround(value))).map((term) => term.lexeme.replace(/^[+-]/, "")))
    const [lexeme] = found
    return found.size === 1 && lexeme !== undefined ? `${value < 0 ? "-" : ""}${lexeme}` : undefined
  }
  const unfolded = leaves !== undefined && leaves.length === terms.length && leaves.every(({ value, unit }) => authored(value, unit) !== undefined)
  if (!math || unfolded) return { decimal: authored }
  const grid = readable ? foldGrid(terms, product) : undefined
  return {
    decimal(value, unit) {
      if (grid === undefined || !Number.isFinite(value)) return undefined
      const amount = unit === "%" ? value * 100 : value
      return gridDecimal(Math.round(amount * grid) / grid, grid)
    },
  }
}

/** Every number of a typed value with its unit, in the order of the syntax tree. */
export const typedNumbers = (value: unknown): readonly { readonly value: number; readonly unit: string }[] => {
  if (typeof value === "number") return [{ value, unit: "" }]
  if (Array.isArray(value)) return value.flatMap(typedNumbers)
  if (typeof value !== "object" || value === null) return []
  if ("value" in value && typeof value.value === "number") {
    if ("unit" in value) return [{ value: value.value, unit: value.unit as string }]
    const type = "type" in value ? value.type : undefined
    return [{ value: value.value, unit: type === "percentage" ? "%" : type === "flex" ? "fr" : "" }]
  }
  return Object.values(value).flatMap(typedNumbers)
}

/** The authored decimal of a number, or the initial value that the grammar supplies for an omitted one. */
export const decimalOr = (numbers: AuthoredNumbers, value: number, initial: number): string | undefined =>
  numbers.decimal(value, "") ?? (value === initial ? String(initial) : undefined)
