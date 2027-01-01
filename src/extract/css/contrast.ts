import type { checkContrast, ColorInput } from "../../check/color/contrast"
import { parseColor } from "../../check/color/contrast"
import { cssWide, invalid, styleAnchors, unknown, unset, valueOf, type CssValue, type Reading } from "./cascade"
import { colorPropertyValue, effectiveColorInput, paintIssue, readBackgroundColor, singleColor } from "./color"
import { caseId, lowerCases, type CssCaseSite, type Modeled, type ModelInput } from "./model"
import { cssWords, isSymbol, splitCss, type CssToken, type Declaration } from "./syntax"
import { cssValueText, type StyleValues } from "./values"

export type ContrastCheckInput = Parameters<typeof checkContrast>[0]

export interface CssContrastCase {
  readonly site: CssCaseSite
  readonly input: ContrastCheckInput
  readonly textSize: "normal" | "large" | "unknown"
}

const colorProperties = new Set(["color", "background", "background-color", "-webkit-text-fill-color"])
const numericSize = /^([0-9]+(?:\.[0-9]+)?|\.[0-9]+)(px|pt)$/i
const sizeUnits = /^([0-9]+(?:\.[0-9]+)?|\.[0-9]+)(?:%|[a-z]+)$/i
const sizeKeywords = ["xx-small", "x-small", "small", "medium", "large", "x-large", "xx-large", "xxx-large", "larger", "smaller"]

const parseFont = (tokens: readonly CssToken[]): Reading<{ readonly size: string; readonly weight: number }> => {
  const words = cssWords(tokens)
  let weight: number | undefined
  const flags = new Set<string>()
  for (let i = 0; i < words.length; i += 1) {
    const word = words[i]!
    const slots = splitCss(word, (token) => isSymbol(token, "/"))
    const size = cssValueText(slots[0]!).toLowerCase()
    if (sizeUnits.test(size) || sizeKeywords.includes(size) || size === "0" || size.startsWith("calc(")) {
      let familyAt = i + 1
      if (slots.length > 2) return invalid
      let lineHeight = slots[1] === undefined ? undefined : cssValueText(slots[1])
      const next = words[familyAt]
      if ((lineHeight === "" || lineHeight === undefined) && isSymbol(next?.[0], "/")) {
        lineHeight = cssValueText(next!.slice(1))
        familyAt += 1
      }
      if (lineHeight === "") {
        const unit = words[familyAt]
        if (unit === undefined) return invalid
        lineHeight = cssValueText(unit)
        familyAt += 1
      }
      if (lineHeight !== undefined && !/^((?:\d*\.\d+|\d+)(?:%|[a-z]+)?|normal)$/i.test(lineHeight)) return unknown("font shorthand line height needs CSS value resolution")
      const families = words.slice(familyAt).flat()
      if (families.length === 0 || families.some((token) => token.kind !== "ident" && token.kind !== "string" && !isSymbol(token, ","))) return invalid
      if (isSymbol(families[0], ",") || isSymbol(families.at(-1), ",")) return invalid
      return valueOf({ size, weight: weight ?? 400 })
    }
    if (size === "normal") continue
    if (size === "bold" || (/^\d+(?:\.\d+)?$/.test(size) && Number(size) >= 1 && Number(size) <= 1000)) {
      if (weight !== undefined) return invalid
      weight = size === "bold" ? 700 : Number(size)
    } else if (["italic", "oblique", "small-caps"].includes(size)) {
      const group = size === "small-caps" ? "variant" : "style"
      if (flags.has(group)) return invalid
      flags.add(group)
    } else return unknown("font shorthand needs computed font-size and font-weight")
  }
  return invalid
}

const fontValue = (tokens: readonly CssToken[], declaration: Declaration, weight: boolean): Reading<number> => {
  const wide = cssWide(tokens)
  if (wide === "initial") return weight ? valueOf(400) : unknown("initial font size depends on browser and user defaults")
  if (wide === "inherit" || wide === "unset") return unset
  if (wide !== undefined) return unknown(`font depends on ${wide}`)
  const shorthand = declaration.property === "font" ? parseFont(tokens) : undefined
  if (shorthand !== undefined && shorthand.kind !== "value") return shorthand
  if (weight && shorthand?.kind === "value") return valueOf(shorthand.value.weight)
  const raw = shorthand?.kind === "value" ? shorthand.value.size : cssValueText(tokens).toLowerCase()
  if (weight) {
    if (raw === "bold") return valueOf(700)
    if (raw === "normal") return valueOf(400)
    if (/^\d+(?:\.\d+)?$/.test(raw) && Number(raw) >= 1 && Number(raw) <= 1000) return valueOf(Number(raw))
  } else {
    const size = numericSize.exec(raw)
    if (size !== null) return valueOf(size[2]!.toLowerCase() === "pt" ? (Number(size[1]) * 4) / 3 : Number(size[1]))
    if (raw === "0") return valueOf(0)
  }
  return unknown(`font ${weight ? "weight" : "size"} needs computed text metrics`)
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
      const fill = colorPropertyValue(textFill, undefined) ?? (rootFill === undefined ? undefined : colorPropertyValue(rootFill, undefined))
      const bg = values.read("background-color", ["background"], readBackgroundColor)
      if (fg.kind === "unknown") return fg.reason
      if (bg.kind === "unknown") return bg.reason
      if (fg.kind === "missing" && bg.kind === "missing" && fill === undefined) return undefined
      const paint = paintIssue(values)
      if (paint !== undefined) return paint

      const needsComputedColor = fill === undefined || (bg.kind === "value" && bg.value === "currentcolor")
      let computedColor = colorPropertyValue(fg, undefined)
      if (needsComputedColor && fg.kind === "value" && fg.value === "initial") return "the CSS initial text color depends on user-agent system paint"
      if (needsComputedColor && computedColor === undefined) {
        if (cascade.hasAncestorDeclaration("color")) return "foreground needs the computed color of the actual ancestor"
        const inherited = values.read("color", [], singleColor, true)
        if (inherited.kind === "unknown") return inherited.reason
        computedColor = colorPropertyValue(inherited, undefined)
      }
      const foreground = fill ?? computedColor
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
      const ownFill = fill !== undefined && textFill.kind === "value" && textFill.declaration !== undefined
      if (ownFill ? !declaredHere(textFill) : fg.kind === "value" && fg.declaration !== undefined ? !declaredHere(fg) : !declaredHere(bg)) return undefined
      const textSize = classifyText(values)
      return { site, textSize, input: { id: caseId(site), foreground, background: effective.value, ...(textSize === "large" ? { isLargeText: true } : {}) } }
    }
  )
