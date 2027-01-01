import { isIdent, isSymbol, type CssToken } from "./syntax"

export interface SiblingIndex {
  readonly step: number
  readonly offset: number
  readonly ofType: boolean
}

const integer = (text: string, signed: boolean): number | undefined => {
  const raw = signed && (text.startsWith("+") || text.startsWith("-")) ? text.slice(1) : text
  if (raw === "" || [...raw].some((char) => char < "0" || char > "9")) return undefined
  const value = Number(text)
  return Number.isSafeInteger(value) && Math.abs(value) <= 1_000_000_000 ? value : undefined
}

const numberOf = (token: CssToken | undefined, signed: boolean): number | undefined => (token?.kind === "number" ? integer(token.value, signed) : undefined)

/** Lower the CSS An+B token grammar. In `2n` the number and unit are
 * adjacent. In `n-2` the negative offset is part of the identifier token. */
export const parseSiblingIndex = (tokens: readonly CssToken[], ofType: boolean): SiblingIndex | undefined => {
  const terms = tokens.flatMap((token, original) => (token.kind === "space" ? [] : [{ token, original }]))
  const first = terms[0]?.token
  if (first === undefined) return undefined
  if (terms.length === 1) {
    if (isIdent(first, "odd")) return { step: 2, offset: 1, ofType }
    if (isIdent(first, "even")) return { step: 2, offset: 0, ofType }
    const value = numberOf(first, true)
    if (value !== undefined) return { step: 0, offset: value, ofType }
  }
  let index = 0
  let step = 1
  const coefficient = numberOf(first, true)
  const plus = isSymbol(first, "+")
  if (coefficient !== undefined || plus) {
    if (terms[1]?.original !== terms[0]!.original + 1 || terms[1]?.token.gap === true) return undefined
    step = coefficient ?? 1
    index++
  }
  const symbol = terms[index]?.token
  if (symbol?.kind !== "ident") return undefined
  let unit = symbol.value.toLowerCase()
  if (unit.startsWith("-n") && index === 0) {
    step = -1
    unit = unit.slice(1)
  }
  const rest = terms.slice(index + 1).map(({ token }) => token)
  let offset: number | undefined
  if (unit === "n") {
    if (rest.length === 0) offset = 0
    else if (rest.length === 1 && (rest[0]?.value.startsWith("-") || rest[0]?.value.startsWith("+"))) offset = numberOf(rest[0], true)
    else if (rest.length === 2 && (isSymbol(rest[0], "+") || isSymbol(rest[0], "-"))) {
      const magnitude = numberOf(rest[1], false)
      if (magnitude !== undefined) offset = rest[0]!.value === "-" ? -magnitude : magnitude
    }
  } else if (unit === "n-" && rest.length === 1) {
    const magnitude = numberOf(rest[0], false)
    if (magnitude !== undefined) offset = -magnitude
  } else if (unit.startsWith("n-") && rest.length === 0) {
    const magnitude = integer(unit.slice(2), false)
    if (magnitude !== undefined) offset = -magnitude
  }
  return offset === undefined ? undefined : { step, offset, ofType }
}

export const matchesSiblingIndex = (index: number, expression: SiblingIndex): boolean => {
  const { step, offset } = expression
  if (step === 0) return index === offset
  const difference = index - offset
  return difference % step === 0 && difference / step >= 0
}
