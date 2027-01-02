// Web fonts that can replace a fallback font after the first rendered frame.
import { typedValue } from "../../../lang/css/declaration"
import { cssText, isIdent, type CssToken, type FontFaceRule } from "../syntax"
import { firstFontFamily } from "../reflow/fonts"
import type { Trace } from "./trace"

export interface SwappingFace {
  readonly rule: FontFaceRule
  readonly family: string
  /** The descriptors that change the metrics or the time of the swap. */
  readonly descriptors: string
}

const metricDescriptors = new Set(["size-adjust", "ascent-override", "descent-override", "line-gap-override", "font-display"])

/** A local or embedded source is ready for the first layout. A source on a server is not. */
const hasRemoteSource = (src: readonly CssToken[]): boolean =>
  src.some((token, index) => isIdent(token, "url") && !(src.slice(index + 2).find(({ kind }) => kind !== "space")?.value ?? "").trimStart().toLowerCase().startsWith("data:"))

export const swappingFaces = (rules: readonly FontFaceRule[]): readonly SwappingFace[] =>
  rules.flatMap((rule) => {
    const last = (name: string): readonly CssToken[] => rule.declarations.findLast(({ property }) => property === name)?.value ?? []
    const family = firstFontFamily(last("font-family"))
    // `optional` keeps the fallback for the life of the page when the font is late.
    if (family === undefined || !hasRemoteSource(last("src")) || cssText(last("font-display")).toLowerCase() === "optional") return []
    const descriptors = rule.declarations.filter(({ property }) => metricDescriptors.has(property)).map(({ property, value }) => `${property}: ${cssText(value)}`)
    return [{ rule, family, descriptors: descriptors.join("; ") }]
  })

/** The font keys of rendered text whose family list can select the face. */
export const affectedFonts = ({ scene, styles }: Trace, { family }: SwappingFace): ReadonlySet<string> => {
  const nodes = new Set([...(scene?.boxes ?? []), ...(scene?.text ?? [])].map(({ node }) => node))
  const keys = new Set<string>()
  for (const node of nodes) {
    const { families, fontKey } = styles.text(node)
    const list = typedValue("font-family", families)
    if (list === undefined || list.some((name) => name.toLowerCase() === family)) keys.add(fontKey)
  }
  return keys
}
