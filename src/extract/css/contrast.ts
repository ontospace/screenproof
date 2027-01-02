import type { FontSize, FontWeight } from "lightningcss"
import type { checkContrast, ColorInput } from "../../check/color/contrast"
import { parseColor } from "../../check/color/contrast"
import { typedValue } from "../../lang/css/declaration"
import { authoredNumbers, type AuthoredNumbers } from "../../lang/css/math"
import { cssWide, invalid, styleAnchors, unknown, unset, valueOf, type CssValue, type Reading } from "./cascade"
import { colorPropertyValue, effectiveColorInput, paintIssue, readBackgroundColor, singleColor, usesCurrentColor } from "./color"
import { caseId, lowerCases, type CssCaseSite, type Modeled, type ModelInput } from "./model"
import { cssText, type CssToken, type Declaration } from "./syntax"
import { cssValueText, type StyleValues } from "./values"

export type ContrastCheckInput = Parameters<typeof checkContrast>[0]

export interface CssContrastCase {
  readonly site: CssCaseSite
  readonly input: ContrastCheckInput
  readonly textSize: "normal" | "large" | "unknown"
}

const colorProperties = new Set(["color", "background", "background-color", "-webkit-text-fill-color"])
const fontSize = (size: FontSize | undefined, numbers: AuthoredNumbers): Reading<number> => {
  const length = size?.type === "length" && size.value.type === "dimension" ? size.value.value : undefined
  if (length?.value === 0) return valueOf(0)
  const amount = length !== undefined && (length.unit === "px" || length.unit === "pt") ? numbers.decimal(length.value, length.unit) : undefined
  if (amount === undefined || length === undefined) return unknown("font size needs computed text metrics")
  if (length.value < 0) return invalid
  return valueOf(length.unit === "pt" ? (Number(amount) * 4) / 3 : Number(amount))
}

const fontWeight = (weight: FontWeight | undefined, numbers: AuthoredNumbers): Reading<number> => {
  if (weight?.type !== "absolute") return unknown("font weight needs computed text metrics")
  if (weight.value.type !== "weight") return valueOf(weight.value.type === "bold" ? 700 : 400)
  const amount = numbers.decimal(weight.value.value, "")
  if (amount === undefined) return unknown("font weight needs computed text metrics")
  return Number(amount) >= 1 && Number(amount) <= 1000 ? valueOf(Number(amount)) : invalid
}

const fontValue = (tokens: readonly CssToken[], declaration: Declaration, weight: boolean): Reading<number> => {
  const wide = cssWide(tokens)
  if (wide === "initial") return weight ? valueOf(400) : unknown("initial font size depends on browser and user defaults")
  if (wide === "inherit" || wide === "unset") return unset
  if (wide !== undefined) return unknown(`font depends on ${wide}`)
  const text = cssText(tokens)
  const numbers = authoredNumbers(tokens)
  if (declaration.property !== "font") return weight ? fontWeight(typedValue("font-weight", text), numbers) : fontSize(typedValue("font-size", text), numbers)
  const font = typedValue("font", text)
  if (font === undefined) return unknown("font shorthand needs computed font-size and font-weight")
  return weight ? fontWeight(font.weight, numbers) : fontSize(font.size, numbers)
}

const classifyText = (values: StyleValues): CssContrastCase["textSize"] => {
  const size = values.read("font-size", ["font"], (tokens, decl) => fontValue(tokens, decl, false))
  if (size.kind !== "value") return "unknown"
  if (size.value >= 24) return "large"
  if (size.value < 56 / 3) return "normal"
  const weight = values.read("font-weight", ["font"], (tokens, decl) => fontValue(tokens, decl, true))
  return weight.kind === "value" ? (weight.value >= 700 ? "large" : "normal") : "unknown"
}

const visibility = (values: StyleValues): CssValue<boolean> => {
  for (const [property, suppress] of [
    ["display", "none"],
    ["visibility", "hidden"],
    ["content-visibility", "hidden"],
  ] as const) {
    const result = values.read(property, [], (tokens) => valueOf(cssValueText(tokens)))
    if (result.kind === "unknown") return result
    if (result.kind === "value" && result.value.toLowerCase() === suppress) return valueOf(false)
  }
  return valueOf(true)
}

export const lowerContrast = (input: ModelInput): readonly Modeled<CssContrastCase>[] =>
  lowerCases<CssContrastCase>(
    "contrast",
    input,
    styleAnchors(input.rules, (property) => colorProperties.has(property)),
    (values, cascade, site) => {
      const visible = visibility(values)
      if (visible.kind === "unknown") return visible.reason
      if (visible.kind === "value" && !visible.value) return undefined

      const fg = values.read("color", [], singleColor)
      const textFill = values.read("-webkit-text-fill-color", [], singleColor)
      if (textFill.kind === "unknown") return textFill.reason
      const inheritsFill = textFill.kind !== "value" || textFill.value === "inherit"
      if (inheritsFill && cascade.hasAncestorDeclaration("-webkit-text-fill-color")) return "an intermediate ancestor can supply the text fill color"
      const rootFill = inheritsFill ? values.read("-webkit-text-fill-color", [], singleColor, true) : undefined
      if (rootFill?.kind === "unknown") return rootFill.reason
      // The fill keeps `currentcolor` through inheritance, so the element supplies the text color.
      const fillRead = inheritsFill ? rootFill : textFill
      const hasFill = fillRead?.kind === "value" && fillRead.value !== "inherit" && fillRead.value !== "initial"
      const bg = values.read("background-color", ["background"], readBackgroundColor)
      if (fg.kind === "unknown") return fg.reason
      if (bg.kind === "unknown") return bg.reason
      if (fg.kind === "missing" && bg.kind === "missing" && !hasFill) return undefined
      const paint = paintIssue(values)
      if (paint !== undefined) return paint

      const needsComputedColor = !hasFill || usesCurrentColor(fillRead.value) || (bg.kind === "value" && usesCurrentColor(bg.value))
      let computedColor = colorPropertyValue(fg, undefined)
      if (needsComputedColor && fg.kind === "value" && fg.value === "initial") return "the CSS initial text color depends on user-agent system paint"
      if (needsComputedColor && computedColor === undefined) {
        if (cascade.hasAncestorDeclaration("color")) return "foreground needs the computed color of the actual ancestor"
        const inherited = values.read("color", [], singleColor, true)
        if (inherited.kind === "unknown") return inherited.reason
        const parentColor = colorPropertyValue(inherited, undefined)
        computedColor = fg.kind === "value" && fg.value !== "inherit" ? colorPropertyValue(fg, parentColor) : parentColor
      }
      const foreground = hasFill ? colorPropertyValue(fillRead, computedColor) : computedColor
      if (foreground === undefined) return "foreground color, including user-agent defaults, cannot be determined"
      const background = colorPropertyValue(bg, computedColor) ?? (bg.kind === "unset" || bg.kind === "missing" ? "transparent" : undefined)
      if (background === undefined) return "explicitly inherited background requires the actual parent element"

      let backdrop: ColorInput | undefined
      const bgColor = parseColor(background)
      if (bgColor.ok && bgColor.value.a.lo < 1) {
        if (cascade.hasAncestorDeclaration("background-color", ["background"])) return "the painted backdrop depends on an intermediate ancestor"
        const rootPaint = paintIssue(values, true)
        if (rootPaint !== undefined) return rootPaint
        const rootBg = values.read("background-color", ["background"], readBackgroundColor, true)
        if (rootBg.kind === "unknown") return rootBg.reason
        const rootFg = values.read("color", [], singleColor, true)
        backdrop = colorPropertyValue(rootBg, colorPropertyValue(rootFg, undefined))
      }
      const effective = effectiveColorInput(background, backdrop)
      if (effective.kind !== "value") return effective.kind === "unknown" ? effective.reason : "the effective background cannot be determined"
      const declaredHere = (read: CssValue<string>): boolean => {
        if ((read.kind !== "value" && read.kind !== "unset") || read.declaration === undefined) return false
        return input.rules.some((rule) => rule.file === site.file && rule.line === site.line && rule.declarations.some(({ order }) => order === read.declaration!.order))
      }
      const ownFill = hasFill && textFill.kind === "value" && textFill.declaration !== undefined
      if (ownFill ? !declaredHere(textFill) : fg.kind === "value" && fg.declaration !== undefined ? !declaredHere(fg) : !declaredHere(bg)) return undefined
      const textSize = classifyText(values)
      return { site, textSize, input: { id: caseId(site), foreground, background: effective.value, ...(textSize === "large" ? { isLargeText: true } : {}) } }
    }
  )
