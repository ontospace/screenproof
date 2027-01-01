// The components of a property value, matched by the css-tree property grammar. They keep the exact authored tokens.
import { lexer, property as propertyParts } from "css-tree"
import { typedValue, type PropertyName } from "./declaration"
import { componentValues, cssText, isSymbol, type CssToken } from "./tokens"

interface Match {
  readonly name?: string
  readonly token?: string
  readonly parts: readonly Match[]
}

/** The match tree of css-tree has more forms than its published type. */
const readMatch = (node: unknown): Match => {
  if (typeof node !== "object" || node === null) return { parts: [] }
  const name = "syntax" in node && typeof node.syntax === "object" && node.syntax !== null && "name" in node.syntax ? node.syntax.name : undefined
  return {
    parts: "match" in node && Array.isArray(node.match) ? node.match.map(readMatch) : [],
    ...(typeof name === "string" ? { name } : {}),
    ...("token" in node && typeof node.token === "string" ? { token: node.token } : {}),
  }
}

const matchProperty = (property: string, tokens: readonly CssToken[]): readonly Match[] | undefined => {
  const { matched } = lexer.matchProperty(property, cssText(tokens))
  return matched === null ? undefined : readMatch(matched).parts
}

const lexemes = ({ token, parts }: Match): readonly string[] => (token === undefined ? parts.flatMap(lexemes) : [token])
const text = (match: Match): string => lexemes(match).join(" ")
const values = (match: Match): readonly CssToken[] => componentValues(text(match)) ?? []
const findPart = (parts: readonly Match[], name: string): Match | undefined => {
  for (const part of parts) {
    const found = part.name === name ? part : findPart(part.parts, name)
    if (found !== undefined) return found
  }
  return undefined
}

/** The one to four values of a box shorthand such as `margin` or `inset-block`. */
export const boxParts = (property: string, tokens: readonly CssToken[]): readonly (readonly CssToken[])[] | undefined => matchProperty(property, tokens)?.map(values)

/** A browser can accept a value that css-tree rejects when lightningcss accepts it, or when it calls a function. */
export const mayBeValid = (property: string, tokens: readonly CssToken[]): boolean =>
  tokens.some((token) => isSymbol(token, "(")) || typedValue(property as PropertyName, cssText(tokens)) !== undefined

/** The line width of a border shorthand. It is absent when the shorthand uses the initial width. */
export const borderLineWidth = (property: string, tokens: readonly CssToken[]): readonly CssToken[] | undefined => {
  const width = findPart(matchProperty(property, tokens) ?? [], "line-width")
  return width === undefined ? undefined : values(width)
}

export interface FontParts {
  readonly size: readonly CssToken[]
  readonly height?: readonly CssToken[]
  readonly families: string
  /** Every style, variant, weight, and width component has its initial value. */
  readonly regular: boolean
}

export const fontParts = (tokens: readonly CssToken[]): FontParts | undefined => {
  const parts = matchProperty("font", tokens) ?? []
  const at = parts.findIndex((part) => part.name === "font-size")
  const family = parts.findIndex((part) => part.name === "font-family")
  if (at < 0 || family < 0) return undefined
  const height = parts.find((part) => part.name === "line-height")
  return {
    size: values(parts[at]!),
    regular: parts.slice(0, at).every((part) => ["normal", "400"].includes(text(part).toLowerCase())),
    families: parts
      .slice(family)
      .map((part) => (part.token === "," ? ", " : text(part)))
      .join("")
      .toLowerCase(),
    ...(height === undefined ? {} : { height: values(height) }),
  }
}

/** The keywords of a value that follows the property grammar. */
export const propertyKeywords = (property: string, tokens: readonly CssToken[]): ReadonlySet<string> | undefined =>
  matchProperty(property, tokens) === undefined ? undefined : new Set(tokens.filter((token) => token.kind === "ident").map((token) => token.value.toLowerCase()))

/** A property name without its vendor prefix. */
export const baseProperty = (name: string): string => propertyParts(name).basename
