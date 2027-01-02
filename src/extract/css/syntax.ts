// The stylesheet model and its component values. lightningcss does all CSS parsing in src/lang/css.
import type { CssSite, CssSource, Stylesheets } from "../../lang/css/model"
import { parseStylesheets as parseCss } from "../../lang/css/stylesheet"
import type { CompiledSource, StyleOrigin } from "../../lang/scss/origin"

export type {
  AnimationFrame,
  CssContext,
  CssSelector,
  CssSite,
  CssSource,
  Declaration,
  FontFaceRule,
  KeyframesRule,
  MediaCondition,
  OpaqueCondition,
  StyleRule,
  Stylesheets,
} from "../../lang/css/model"
export { parseMediaCondition } from "../../lang/css/stylesheet"
export { componentValues, cssText, cssWords, isIdent, isSymbol, matchingEnd, splitCss, tokenizeCss, topLevelIndex, trimCss, type CssToken } from "../../lang/css/tokens"

/** Read stylesheets in cascade order. Positions in compiled CSS become positions in the authored file. */
export const parseStylesheets = (sources: readonly CssSource[], available: readonly CssSource[] = sources): Stylesheets => {
  const sheets = parseCss(sources, available)
  const origins = new Map<string, StyleOrigin>()
  for (const { filePath, origin } of [...available, ...sources] as readonly CompiledSource[]) if (origin !== undefined) origins.set(filePath, origin)
  if (origins.size === 0) return sheets
  const at = <T extends CssSite>(item: T): T => {
    const origin = origins.get(item.file)
    return origin === undefined ? item : { ...item, ...origin.site(item.line) }
  }
  const placed = <T extends CssSite & { readonly entry?: string }>(item: T): T => {
    const entry = item.entry === undefined ? undefined : origins.get(item.entry)?.entry
    return { ...at(item), ...(entry === undefined ? {} : { entry }) }
  }
  return {
    ...sheets,
    rules: sheets.rules.map((rule) => ({ ...placed(rule), declarations: rule.declarations.map(at) })),
    keyframes: sheets.keyframes.map((rule) => ({ ...placed(rule), frames: rule.frames.map((frame) => ({ ...frame, declarations: frame.declarations.map(at) })) })),
    issues: sheets.issues.map((issue) => origins.get(issue.file)?.failure ?? at(issue)),
    ...(sheets.fonts === undefined ? {} : { fonts: sheets.fonts.map((rule) => ({ ...placed(rule), declarations: rule.declarations.map(at) })) }),
  }
}
