import { cssWide, unknown, valueOf } from "../cascade"
import type { DocumentElement } from "../document"
import { cssText } from "../syntax"
import { LayoutUnsupported } from "./geometry"
import type { ElementStyles, TextStyle, WhiteSpace } from "./styles"

export const whiteSpace = (styles: ElementStyles, node: DocumentElement, parent: TextStyle | undefined): WhiteSpace => {
  const mode = styles.word(
    node,
    "white-space",
    node.tag === "pre" ? "pre" : "normal",
    ["normal", "nowrap", "pre", "pre-line", "pre-wrap", "break-spaces"],
    node.tag === "pre" ? "pre" : parent?.whiteSpace
  )
  const collapse = mode === "pre" || mode === "pre-wrap" ? "preserve" : mode === "pre-line" ? "preserve-breaks" : mode === "break-spaces" ? "break-spaces" : "collapse"
  const wrap = mode === "pre" || mode === "nowrap" ? "nowrap" : "wrap"
  const read = <T extends string>(property: string, shorthandValue: T, neutral: T, inherited: T, accepted: readonly T[]): T =>
    styles.get(
      node,
      styles.styles(node).read(property, property === "text-wrap-mode" ? ["white-space", "text-wrap"] : ["white-space"], (tokens, declaration) => {
        const wide = cssWide(tokens)
        if (wide === "inherit" || wide === "unset") return valueOf(inherited)
        if (wide === "initial") return valueOf(neutral)
        if (wide !== undefined) return unknown(`CSS '${property}: ${wide}' needs its origin or layer context.`)
        if (declaration.property === "white-space") return valueOf(shorthandValue)
        const value = cssText(tokens).toLowerCase() as T
        return accepted.includes(value) ? valueOf(value) : unknown(`CSS '${property}' needs a supported whitespace mode.`)
      }),
      shorthandValue
    )
  const inheritedCollapse =
    parent?.whiteSpace === "pre" || parent?.whiteSpace === "pre-wrap"
      ? "preserve"
      : parent?.whiteSpace === "pre-line"
        ? "preserve-breaks"
        : parent?.whiteSpace === "break-spaces"
          ? "break-spaces"
          : "collapse"
  const inheritedWrap = parent?.whiteSpace === "pre" || parent?.whiteSpace === "nowrap" ? "nowrap" : "wrap"
  const actualCollapse = read("white-space-collapse", collapse, "collapse", inheritedCollapse, ["collapse", "preserve", "preserve-breaks", "break-spaces"])
  const actualWrap = read("text-wrap-mode", wrap, "wrap", inheritedWrap, ["wrap", "nowrap"])
  if ((actualCollapse === "preserve-breaks" || actualCollapse === "break-spaces") && actualWrap === "nowrap")
    throw new LayoutUnsupported(node, "The whitespace collapse and no-wrap combination needs separate line-breaking state.")
  if (actualCollapse === "preserve") return actualWrap === "wrap" ? "pre-wrap" : "pre"
  if (actualCollapse === "preserve-breaks") return "pre-line"
  if (actualCollapse === "break-spaces") return "break-spaces"
  return actualWrap === "wrap" ? "normal" : "nowrap"
}
