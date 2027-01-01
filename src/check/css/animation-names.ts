// The keyframe names of an animation declaration.
import { typedValue } from "../../lang/css/declaration"
import type { Declaration } from "../../lang/css/model"
import { cssText, isSymbol } from "../../lang/css/tokens"
import { isValidDeclaration, wideKeyword } from "./cascade"

export type AnimationNames = { readonly kind: "names"; readonly values: readonly string[] } | { readonly kind: "unknown"; readonly reason: string }

export const lowerAnimationName = ({ property, value }: Declaration): AnimationNames => {
  if (wideKeyword(value) !== undefined) return { kind: "names", values: [] }
  const text = cssText(value)
  const typed = property === "animation" ? typedValue("animation", text)?.map(({ name }) => name) : typedValue("animation-name", text)
  if (typed !== undefined) return { kind: "names", values: typed.flatMap((name) => (name.type === "none" ? [] : [name.value])) }
  if (value.some((token) => isSymbol(token, "("))) return { kind: "unknown", reason: `'${text}' needs computed values` }
  // A browser discards an invalid declaration, so it names nothing.
  return isValidDeclaration(property, value) ? { kind: "unknown", reason: `'${text}' has a form that the parser does not type` } : { kind: "names", values: [] }
}
