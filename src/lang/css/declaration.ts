// Typed declaration values. Substituted values are parsed again through the same entry point.
import { cssEngine, decodeCss, encodeCss, type TypedDeclaration } from "./engine"
import { typedNumbers } from "./math"
import { componentValues, cssText } from "./tokens"

const typed = new Map<string, TypedDeclaration | null>()
const limit = 4096

const remember = <T>(cache: Map<string, T>, key: string, value: T): T => {
  if (cache.size >= limit) cache.delete(cache.keys().next().value!)
  cache.set(key, value)
  return value
}

/** Parse one property value. The result is undefined when the text is not one declaration. */
export const typedDeclaration = (property: string, text: string): TypedDeclaration | undefined => {
  const key = `${property}:${text}`
  const cached = typed.get(key)
  if (cached !== undefined) return cached ?? undefined
  const engine = cssEngine()
  if (engine === undefined) return undefined
  const found: TypedDeclaration[] = []
  try {
    engine.transformStyleAttribute({ filename: "value.css", code: encodeCss(key), visitor: { Declaration: (declaration) => void found.push(declaration) } })
  } catch {
    found.length = 0
  }
  return remember(typed, key, found.length === 1 ? found[0]! : null) ?? undefined
}

type PropertyValues = { readonly [D in TypedDeclaration as D["property"]]: D extends { readonly value: infer Value } ? Value : never }
export type PropertyName = Exclude<keyof PropertyValues, "custom" | "unparsed">
export type PropertyValue<Name extends PropertyName> = PropertyValues[Name]

const absoluteUnits = new Set(["px", "in", "cm", "mm", "q", "pt", "pc"])
const isPixel = ({ value, unit }: { readonly value: number; readonly unit: string }): boolean => unit === "px" && value !== 0

/** lightningcss reads a unitless length as pixels, which CSS permits only in quirks mode.
 * After every absolute unit becomes `q`, a pixel length can come only from a unitless number. */
const hasUnitlessLength = (property: string, text: string, value: unknown): boolean => {
  if (!typedNumbers(value).some(isPixel)) return false
  const tokens = componentValues(text) ?? []
  const united = (index: number): boolean => {
    const unit = tokens[index + 1]
    return unit !== undefined && unit.gap !== true && (unit.kind === "ident" || unit.value === "%")
  }
  if (!tokens.some((token, index) => token.kind === "number" && Number(token.value) !== 0 && !united(index))) return false
  const probe = tokens.map((token, index) =>
    token.kind === "ident" && token.gap !== true && tokens[index - 1]?.kind === "number" && absoluteUnits.has(token.value.toLowerCase())
      ? { ...token, value: "q", text: "q" }
      : token
  )
  const declaration = typedDeclaration(property, cssText(probe))
  return declaration === undefined || !("value" in declaration) || typedNumbers(declaration.value).some(isPixel)
}

/** The typed value of a known property, or undefined when it is invalid in standards mode or unparsed. */
export const typedValue = <Name extends PropertyName>(property: Name, text: string): PropertyValue<Name> | undefined => {
  const declaration = typedDeclaration(property, text)
  if (declaration?.property !== property || !("value" in declaration) || hasUnitlessLength(property, text, declaration.value)) return undefined
  return declaration.value as PropertyValues[Name]
}

/** Print typed declarations. The text carries normalized numbers and colors. */
export const printDeclaration = (declaration: TypedDeclaration): string | undefined => {
  try {
    const { code } = cssEngine()!.transformStyleAttribute({ filename: "value.css", code: encodeCss("--v:0"), visitor: { Declaration: () => declaration } })
    const text = decodeCss(code)
    return text.slice(text.indexOf(":") + 1).trim()
  } catch {
    return undefined
  }
}

/** The authored name of a property identifier, with its vendor prefix. */
export const propertyName = (id: object): string => {
  const name = (id as { readonly property: string }).property
  const prefixes = "vendorPrefix" in id ? id.vendorPrefix : "vendor_prefix" in id ? id.vendor_prefix : undefined
  const prefix = Array.isArray(prefixes) ? (prefixes as unknown[]).find((item) => item !== "none") : undefined
  return typeof prefix === "string" ? `-${prefix}-${name}` : name
}

/** The authored property name of a typed declaration. */
export const declarationName = (declaration: TypedDeclaration): string => {
  if (declaration.property === "custom") return declaration.value.name
  return propertyName(declaration.property === "unparsed" ? declaration.value.propertyId : declaration)
}
