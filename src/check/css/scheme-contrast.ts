// css/scheme-contrast: text contrast of the color pairs that only the dark scheme, or author colors in forced-colors mode, can produce.
import { readBackgroundColor, singleColor } from "../../extract/css/color"
import type { CssProject, StyleEntry } from "../../extract/css-rules/model"
import { typedValue } from "../../lang/css/declaration"
import type { CssSelector } from "../../lang/css/model"
import { cssText, isIdent, isSymbol, matchingEnd, splitCss, type CssToken } from "../../lang/css/tokens"
import { checkContrast, parseColor } from "../color/contrast"
import { SheetIndex, winners, type Winner } from "./cascade"
import { both, either, Environment, mediaFeature, negate } from "./environment"
import { pseudoElement } from "./selectors"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "./solver"
import { inheritedWinners, substitute } from "./substitute"

interface Paint {
  readonly when: string
  readonly entry: StyleEntry
  readonly color?: string
  readonly reason?: string
}

/** System colors that a browser always shows with sufficient contrast. */
const systemPairs = new Set([
  "canvastext canvas",
  "linktext canvas",
  "visitedtext canvas",
  "activetext canvas",
  "graytext canvas",
  "buttontext buttonface",
  "fieldtext field",
  "highlighttext highlight",
  "selecteditemtext selecteditem",
  "marktext mark",
  "accentcolortext accentcolor",
])

/** `light-dark()` follows the used color scheme of the element. */
const schemeCases = (index: SheetIndex, selector: CssSelector, environment: Environment): { readonly dark: string; readonly light: string } => {
  const prefersDark = environment.condition(mediaFeature("prefers-color-scheme", "dark")).yes
  const list = inheritedWinners(index, "color-scheme", selector, environment)
  const supports = ({ entry }: Winner, word: string): boolean => entry.declaration.value.some((token) => isIdent(token, word))
  const dark = either(list.flatMap((winner) => (supports(winner, "dark") ? [both([winner.when, ...(supports(winner, "light") ? [prefersDark] : [])])] : [])))
  return { dark, light: negate(dark) }
}

const expandSchemes = (tokens: readonly CssToken[], cases: ReturnType<typeof schemeCases>): readonly { readonly when: string; readonly value: readonly CssToken[] }[] => {
  const at = tokens.findIndex((token, index) => isIdent(token, "light-dark") && isSymbol(tokens[index + 1], "("))
  if (at < 0) return [{ when: negate("never"), value: tokens }]
  const end = matchingEnd(tokens, at + 1)
  const parts = splitCss(tokens.slice(at + 2, end), (token) => isSymbol(token, ","))
  if (parts.length !== 2) return [{ when: negate("never"), value: tokens }]
  return [cases.light, cases.dark].flatMap((when, side) =>
    expandSchemes([...tokens.slice(0, at), ...parts[side]!, ...tokens.slice(end + 1)], cases).map((item) => ({ when: both([when, item.when]), value: item.value }))
  )
}

const paints = (project: CssProject, index: SheetIndex, property: "color" | "background-color", selector: CssSelector, environment: Environment): readonly Paint[] => {
  const schemes = schemeCases(index, selector, environment)
  return winners(index, property, selector, environment).flatMap(({ entry, when }): readonly Paint[] => {
    const { cases, open } = substitute(project, index, selector, environment, entry.declaration.value)
    const known = cases.flatMap((item) =>
      expandSchemes(item.value, schemes).map((scheme): Paint => {
        const all = both([when, item.when, scheme.when])
        const image = entry.declaration.property === "background" && typedValue("background", cssText(scheme.value))?.some((layer) => layer.image.type !== "none") !== false
        const word = scheme.value.length === 1 ? cssText(scheme.value).toLowerCase() : undefined
        if (word !== undefined && [...systemPairs].some((pair) => pair.split(" ").includes(word))) return { when: all, entry, color: word }
        const reading = property === "color" ? singleColor(scheme.value) : readBackgroundColor(scheme.value, entry.declaration)
        if (image) return { when: all, entry, reason: `'${cssText(scheme.value)}' can paint an image` }
        return reading.kind === "value" && reading.value !== "inherit" && reading.value !== "initial" && reading.value !== "currentcolor"
          ? { when: all, entry, color: reading.value }
          : { when: all, entry, reason: `'${cssText(scheme.value)}' has no fixed color` }
      })
    )
    return [...known, ...open.map((item) => ({ when: both([when, item.when]), entry, reason: item.reason }))]
  })
}

const maxPairs = 256

export const checkSchemeContrast = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    const painted = [...index.all("color"), ...index.all("background-color")]
    for (const [, [source]] of Map.groupBy(painted, (entry) => JSON.stringify(entry.selector.components))) {
      const { selector } = source!
      if (!["", '{"type":"pseudo-element","kind":"before"}', '{"type":"pseudo-element","kind":"after"}'].includes(pseudoElement(selector.components))) continue
      const environment = new Environment()
      const text = paints(project, index, "color", selector, environment)
      const backdrop = paints(project, index, "background-color", selector, environment)
      if (text.length === 0 || backdrop.length === 0) continue
      const images = winners(index, "background-image", selector, environment).filter(
        ({ entry }) => entry.declaration.property === "background-image" && cssText(entry.declaration.value).toLowerCase() !== "none"
      )
      const dark = environment.condition(mediaFeature("prefers-color-scheme", "dark")).yes
      const forced = environment.condition(mediaFeature("forced-colors", "active")).yes
      const kept = either(
        inheritedWinners(index, "forced-color-adjust", selector, environment).flatMap(({ entry, when }) =>
          cssText(entry.declaration.value).toLowerCase() === "none" ? [when] : []
        )
      )
      // Without `forced-color-adjust: none`, the browser replaces both colors in forced-colors mode.
      const special = either([both([dark, negate(forced)]), both([forced, kept])])
      const common = both([negate(dark), negate(forced)])
      const site = { file: source!.declaration.file, line: source!.declaration.line, subject: selector.text }
      if (text.length * backdrop.length > maxPairs) {
        out.report({ ...site, severity: "inconclusive", message: `'${selector.text}' has more than ${maxPairs} color pairs.` })
        continue
      }
      let open: string | undefined
      let failed = false
      for (const front of text)
        for (const back of backdrop) {
          const pair = both([front.when, back.when])
          const reached = await decide(solve, environment, [pair, special])
          if (reached.status === "unsat") continue
          // The light scheme shows the same pair, so a11y/contrast owns it.
          if (reached.status === "sat" && (await decide(solve, environment, [pair, common])).status === "sat") continue
          if (reached.status === "unknown") {
            open ??= reached.reason
            continue
          }
          // A transparent background sets no backdrop.
          const surface = back.color === undefined ? undefined : parseColor(back.color)
          if (surface?.ok === true && surface.value.a.hi === 0) continue
          const gap = front.reason ?? back.reason ?? unsupportedText(environment) ?? (images.length > 0 ? "a background image can cover the color" : undefined)
          if (gap !== undefined) {
            open ??= gap
            continue
          }
          if (systemPairs.has(`${front.color} ${back.color}`)) continue
          const { ratio, status } = checkContrast({ id: selector.text, foreground: front.color!, background: back.color! })
          if (status === "proved") continue
          if (status === "inconclusive" || ratio.hi >= 3 || (ratio.lo <= 1 && ratio.hi >= 21)) {
            open ??=
              ratio.hi >= 3 && status === "failed"
                ? `the contrast of ${ratio.lo.toFixed(2)}:1 is sufficient only for large text`
                : `'${front.color}' on '${back.color}' has no fixed contrast`
            continue
          }
          failed = true
          const { declaration } = front.entry
          out.report({
            file: declaration.file,
            line: declaration.line,
            subject: selector.text,
            severity: "error",
            message: `The text of '${selector.text}' has a contrast of ${ratio.hi.toFixed(2)}:1 when ${reached.witness}: '${front.color}' on '${back.color}' from ${back.entry.declaration.file}:${back.entry.declaration.line}.`,
            witness: JSON.stringify({ element: selector.text, foreground: front.color, background: back.color, ratio: Number(ratio.hi.toFixed(3)), environment: reached.witness }),
          })
        }
      if (open !== undefined) out.report({ ...site, severity: "inconclusive", message: `Cannot decide the dark or forced-colors contrast of '${selector.text}': ${open}.` })
      else if (!failed) out.pass(site.file)
    }
  }
  return out
}
