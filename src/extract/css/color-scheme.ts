// The color-scheme property and the light-dark() function.
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "./cascade"
import { isSymbol, matchingEnd, splitCss, trimCss, type CssToken } from "./syntax"

export type ColorScheme = "light" | "dark"

interface SchemeCall {
  readonly light: readonly CssToken[]
  readonly dark: readonly CssToken[]
  readonly end: number
}

/** The two arguments of light-dark(). Another number of arguments makes the value invalid, and the color reader rejects it. */
export const schemeArguments = (tokens: readonly CssToken[], at: number): SchemeCall | undefined => {
  const end = matchingEnd(tokens, at + 1)
  const items = end < 0 ? [] : splitCss(tokens.slice(at + 2, end), (token) => isSymbol(token, ",")).map(trimCss)
  const [light, dark] = items
  return items.length !== 2 || light === undefined || dark === undefined || light.length === 0 || dark.length === 0 ? undefined : { light, dark, end }
}

/** The used scheme of one color-scheme value. `normal` and a custom name leave the choice to the page and the browser. */
export const readColorScheme = (tokens: readonly CssToken[], preferred: ColorScheme): Reading<ColorScheme | "inherit"> => {
  const wide = cssWide(tokens)
  if (wide === "inherit" || wide === "unset") return unset
  if (wide !== undefined && wide !== "initial") return unknown(`color-scheme depends on '${wide}'`)
  const words = tokens.filter((token) => token.kind !== "space")
  if (words.length === 0 || words.some((token) => token.kind !== "ident")) return invalid
  const names = words.map((token) => token.value.toLowerCase())
  const light = names.includes("light")
  const dark = names.includes("dark")
  if (light && dark) return valueOf(preferred)
  if (light || dark) return valueOf(light ? "light" : "dark")
  return unknown(`'color-scheme: ${names.join(" ")}' leaves the scheme of light-dark() to the page and the browser`)
}
