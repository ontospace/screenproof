// css/focus-indicator: the focus style of an element keeps a visible indicator (WCAG 2.4.7), with a minimum area (2.4.13).
import type { SelectorComponent } from "lightningcss"
import type { CssProject, StyleEntry } from "../../extract/css-rules/model"
import { nonnegativePx } from "../../extract/css/values"
import type { CssSelector } from "../../lang/css/model"
import { cssText, cssWords, isIdent, type CssToken } from "../../lang/css/tokens"
import { settersOf, SheetIndex, wideKeyword, winners, type Winner } from "./cascade"
import { both, either, Environment, mediaFeature, negate } from "./environment"
import { componentKey, compounds, covers } from "./selectors"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "./solver"

const isFocus = (component: SelectorComponent): boolean => component.type === "pseudo-class" && (component.kind === "focus" || component.kind === "focus-visible")
const focusStates: readonly SelectorComponent[] = [
  { type: "pseudo-class", kind: "focus" },
  { type: "pseudo-class", kind: "focus-visible" },
]

/** The element with keyboard focus, and the same element without focus. */
const focusPair = (selector: CssSelector): { readonly focused: CssSelector; readonly resting: CssSelector } | undefined => {
  const last = compounds(selector.components).at(-1)!.components
  if (!last.some(isFocus) || last.some(({ type }) => type === "pseudo-element")) return undefined
  // Only a script can focus this element, so it is not in the keyboard order.
  if (
    last.some(
      (component) =>
        component.type === "attribute" && component.name.toLowerCase() === "tabindex" && component.operation?.operator === "equal" && component.operation.value === "-1"
    )
  )
    return undefined
  // `:focus:not(:focus-visible)` never matches an element with keyboard focus.
  if (last.some((component) => component.type === "pseudo-class" && component.kind === "not" && component.selectors.some((selectors) => selectors.every(isFocus)))) return undefined
  const outer = selector.components.slice(0, selector.components.length - last.length)
  const rest = last.filter((component) => !isFocus(component))
  return {
    focused: { ...selector, components: [...outer, ...rest, ...focusStates] },
    resting: { ...selector, components: [...outer, ...(rest.length === 0 ? [{ type: "universal" } as const] : rest)] },
  }
}

const lineStyles = new Set(["none", "hidden", "dotted", "dashed", "solid", "double", "groove", "ridge", "inset", "outset", "auto"])
const widthWords: Readonly<Record<string, number>> = { thin: 1, medium: 3, thick: 5 }

interface Outline {
  readonly style?: string
  readonly width?: number
  readonly transparent?: boolean
  readonly unknown?: string
}

/** The outline parts that one declaration sets. A shorthand also sets the parts that it does not name. */
const readOutline = (property: string, value: readonly CssToken[]): Outline => {
  const wide = wideKeyword(value)
  const text = cssText(value)
  if (wide === "initial" || wide === "unset") return { style: "none", width: 3, transparent: false }
  if (wide !== undefined) return { unknown: `'${property}: ${text}' depends on another style` }
  const all = cssWords(value)
  const computed = all.filter((tokens) => tokens.some((token) => isIdent(token, "var") || isIdent(token, "env") || isIdent(token, "calc")))
  const words = all.filter((tokens) => !computed.includes(tokens))
  const word = (tokens: readonly CssToken[]): string | undefined => (tokens.length === 1 && tokens[0]!.kind === "ident" ? tokens[0]!.value.toLowerCase() : undefined)
  const style = words.map(word).find((item) => item !== undefined && lineStyles.has(item))
  const widths = words.flatMap((tokens) => {
    const named = word(tokens)
    if (named !== undefined) return widthWords[named] === undefined ? [] : [widthWords[named]]
    if (tokens[0]?.kind !== "number") return []
    const length = nonnegativePx(tokens)
    return [length.kind === "value" ? length.value : undefined]
  })
  const transparent = words.some((tokens) => word(tokens) === "transparent")
  const shorthand = property === "outline"
  // The grammar has one place for each part, so a variable beside a style and a width is the color.
  if (computed.length > 0 && !(shorthand && computed.length === 1 && style !== undefined && widths.length === 1)) return { unknown: `'${property}: ${text}' needs computed values` }
  if (widths.length > 0 && widths[0] === undefined) return { ...(style === undefined ? {} : { style }), unknown: `the outline width in '${text}' is not in pixels` }
  return {
    ...(style !== undefined ? { style } : shorthand ? { style: "none" } : {}),
    ...(widths[0] !== undefined ? { width: widths[0] } : shorthand ? { width: 3 } : {}),
    ...(shorthand || property === "outline-color" ? { transparent } : {}),
  }
}

/** Properties that can show focus instead of an outline. */
const replacements = [
  "box-shadow",
  "border",
  "border-color",
  "border-style",
  "border-width",
  "border-top",
  "border-right",
  "border-bottom",
  "border-left",
  "border-image",
  "border-top-color",
  "border-right-color",
  "border-bottom-color",
  "border-left-color",
  "border-top-width",
  "border-right-width",
  "border-bottom-width",
  "border-left-width",
  "border-block",
  "border-inline",
  "border-block-end",
  "border-inline-start",
  "background",
  "background-color",
  "background-image",
  "color",
  "fill",
  "stroke",
  "filter",
  "text-decoration",
  "text-decoration-line",
  "text-shadow",
  "transform",
  "scale",
  "opacity",
  "font-weight",
]
const empty = new Set(["none", "initial", "unset", "inherit", "revert", "0"])

/** A rule for the focused state that changes another visible property. A value equal to the resting style changes nothing. */
const replacementTerm = (index: SheetIndex, focused: CssSelector, resting: CssSelector, environment: Environment): string => {
  const terms: string[] = []
  for (const property of replacements) {
    const restingValues = new Set(index.matching(property, resting).map((entry) => cssText(entry.declaration.value)))
    for (const { entry, when } of winners(index, property, focused, environment)) {
      const text = cssText(entry.declaration.value)
      if (covers(entry.selector.components, resting.components) || restingValues.has(text) || (empty.has(text.toLowerCase()) && restingValues.size === 0)) continue
      terms.push(when)
    }
  }
  return either(terms)
}

/** A focus style on a pseudo-element or on a related element can be the indicator. */
const relatedIndicator = (project: CssProject, focused: CssSelector): string | undefined => {
  const own = new Set(compounds(focused.components).at(-1)!.components.map(componentKey))
  for (const entry of project.sheets.flatMap((sheet) => sheet.entries)) {
    const parts = compounds(entry.selector.components)
    const generated = parts.at(-1)!.components.some(({ type }) => type === "pseudo-element")
    for (const [position, { components }] of parts.entries()) {
      if (position === parts.length - 1 && !generated) continue
      if (!components.some((component) => isFocus(component) || (component.type === "pseudo-class" && component.kind === "focus-within"))) continue
      const element = components.filter(({ type, ...rest }) => type !== "pseudo-element" && !("kind" in rest && String(rest.kind).startsWith("focus")))
      if (element.every((component) => component.type === "universal" || own.has(componentKey(component)))) return entry.selector.text
    }
  }
  return undefined
}

const forced = mediaFeature("forced-colors", "active")

interface PartCase {
  readonly when: string
  readonly outline: Outline
}

const read = (list: readonly Winner[]): readonly PartCase[] => list.map(({ entry, when }) => ({ when, outline: readOutline(entry.declaration.property, entry.declaration.value) }))

const styled = (entry: StyleEntry): boolean =>
  settersOf("outline-style").includes(entry.declaration.property) ||
  settersOf("outline-width").includes(entry.declaration.property) ||
  entry.declaration.property === "outline-color"

export const checkFocusIndicator = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    const seen = new Set<string>()
    for (const source of sheet.entries) {
      if (!styled(source)) continue
      const pair = focusPair(source.selector)
      if (pair === undefined) continue
      const { focused, resting } = pair
      const key = JSON.stringify(focused.components)
      if (seen.has(key)) continue
      seen.add(key)
      const { declaration, selector } = source
      const site = { file: declaration.file, line: declaration.line, subject: selector.text }
      const environment = new Environment()
      const style = read(winners(index, "outline-style", focused, environment))
      const width = read(winners(index, "outline-width", focused, environment))
      const color = read(winners(index, "outline-color", focused, environment))
      const where = (cases: readonly PartCase[], accepts: (outline: Outline) => boolean): string => either(cases.filter(({ outline }) => accepts(outline)).map(({ when }) => when))
      const removed = either([
        where(style, (outline) => outline.style === "none" || outline.style === "hidden"),
        where(width, (outline) => outline.width === 0),
        // Forced colors replace a transparent outline with a system color.
        both([where(color, (outline) => outline.transparent === true), negate(environment.condition(forced).yes)]),
      ])
      const replaced = replacementTerm(index, focused, resting, environment)
      const lost = await decide(solve, environment, [removed, negate(replaced)])
      const unsupported = unsupportedText(environment)
      const related = relatedIndicator(project, focused)
      if (lost.status === "sat" && unsupported === undefined && related === undefined) {
        out.report({
          ...site,
          severity: "error",
          message: `'${selector.text}' removes the focus outline and sets no other indicator (WCAG 2.4.7).`,
          witness: JSON.stringify({ element: selector.text, state: "keyboard focus", environment: lost.witness }),
        })
        continue
      }
      const unreadable = [...style, ...width, ...color].filter(({ outline }) => outline.unknown !== undefined)
      const open = await decide(solve, environment, [either(unreadable.map(({ when }) => when)), negate(replaced)])
      const reason =
        lost.status === "unknown"
          ? lost.reason
          : lost.status === "sat"
            ? related === undefined
              ? `it depends on ${unsupported}`
              : `'${related}' can show the focus`
            : open.status === "sat"
              ? unreadable[0]!.outline.unknown
              : open.status === "unknown"
                ? open.reason
                : undefined
      if (reason !== undefined) {
        out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether '${selector.text}' keeps a focus indicator: ${reason}.` })
        continue
      }
      const thin = await decide(solve, environment, [
        where(style, (outline) => outline.style !== undefined && !["none", "hidden", "auto"].includes(outline.style)),
        where(width, (outline) => outline.width !== undefined && outline.width > 0 && outline.width < 2),
        negate(replaced),
      ])
      if (thin.status === "sat" && unsupported === undefined)
        out.report({
          ...site,
          severity: "warning",
          message: `The focus outline of '${selector.text}' is thinner than 2px, which is less than the minimum area of WCAG 2.4.13.`,
          witness: JSON.stringify({
            element: selector.text,
            state: "keyboard focus",
            width: `${width.find(({ outline }) => (outline.width ?? 2) < 2)?.outline.width}px`,
            environment: thin.witness,
          }),
        })
      else if (thin.status === "unsat") out.pass(declaration.file)
      else
        out.report({
          ...site,
          severity: "inconclusive",
          message: `Cannot decide the focus outline area of '${selector.text}': ${thin.status === "unknown" ? thin.reason : `it depends on ${unsupported}`}.`,
        })
    }
  }
  return out
}
