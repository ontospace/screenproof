// Markup geometry checks: css/target-size (WCAG 2.5.8) and css/text-spacing-clip (WCAG 1.4.12 / 1.4.4).
import type { MarkupElement } from "../../extract/css-markup/model"
import { typedValue } from "../../lang/css/declaration"
import { cssText } from "../../lang/css/tokens"
import { decimal, Environment } from "../css/environment"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "../css/solver"
import { describe, type Chain } from "./ancestry"
import { fontSizes, lengthTerm, sizes, viewportUnits, type Sizes } from "./lengths"
import { and, everywhere, never, or } from "./match"
import { StyleQuery, type OpenCase, type StyleWorld } from "./style"

const interactiveRoles = new Set(["button", "link", "checkbox", "radio", "tab", "menuitem", "switch"])
const replacedControls = new Set(["input", "select", "textarea", "button"])
const hiddenDisplays = new Set(["none", "contents"])
const inlineExemptDisplays = new Set(["inline"])
const clipOverflows = new Set(["hidden", "clip"])

const isInteractive = (element: MarkupElement): boolean => {
  if (element.kind !== "host") return false
  const tag = element.tag.toLowerCase()
  if (tag === "button" || tag === "select" || tag === "textarea") return true
  if (tag === "a") return element.attributes.has("href")
  if (tag === "input") return element.attributes.get("type")?.toLowerCase() !== "hidden"
  const role = element.attributes.get("role")?.toLowerCase()
  return role !== undefined && interactiveRoles.has(role)
}

const hasTextContent = (element: MarkupElement): boolean => {
  if (element.text === "always" || element.text === "maybe") return true
  return element.children.some(hasTextContent)
}

const keywordSet = (
  query: StyleQuery,
  chain: Chain,
  property: string
): { readonly cases: readonly { readonly when: string; readonly word: string }[]; readonly unset: string; readonly open: readonly OpenCase[] } => {
  const values = query.value(chain, 0, property)
  const cases: { when: string; word: string }[] = []
  const open: OpenCase[] = [...values.open]
  for (const item of values.cases) {
    const word = item.tokens.length === 1 && item.tokens[0]?.kind === "ident" ? item.tokens[0].value.toLowerCase() : undefined
    if (word === undefined) open.push({ when: item.when, reason: `'${property}: ${cssText(item.tokens)}' is not a single keyword` })
    else cases.push({ when: item.when, word })
  }
  return { cases, unset: values.unset, open }
}

const larger = (a: string, b: string): string => `(ite (>= ${a} ${b}) ${a} ${b})`
const smaller = (a: string, b: string): string => `(ite (<= ${a} ${b}) ${a} ${b})`

const combineSizes = (
  list: readonly { readonly when: string; readonly term: string }[],
  combine: (a: string, b: string) => string
): readonly { readonly when: string; readonly term: string }[] => {
  if (list.length === 0) return []
  return list.slice(1).reduce(
    (acc, next) =>
      acc.flatMap((prev) => [
        { when: and([prev.when, next.when]), term: combine(prev.term, next.term) },
        { when: prev.when, term: prev.term },
      ]),
    [list[0]!]
  )
}

/** Pair each `size` case with `min` case (defaulting `min` to `0.0` when automatic). */
const effectiveDimension = (
  primary: Sizes,
  minimum: Sizes
): { readonly cases: readonly { readonly when: string; readonly term: string }[]; readonly open: readonly OpenCase[]; readonly auto: string } => {
  const cases: { when: string; term: string }[] = []
  const open: OpenCase[] = [...primary.open, ...minimum.open]
  for (const p of primary.cases) {
    if (minimum.automatic !== never) cases.push({ when: and([p.when, minimum.automatic]), term: p.term })
    for (const m of minimum.cases) cases.push({ when: and([p.when, m.when]), term: larger(p.term, m.term) })
  }
  // When primary is `auto` (content-sized), a `min-*` still gives a lower bound if >= threshold.
  for (const m of minimum.cases) {
    if (primary.automatic !== never) cases.push({ when: and([primary.automatic, m.when]), term: m.term })
  }
  const auto = and([primary.automatic, minimum.automatic])
  return { cases: cases.filter(({ when }) => when !== never), open, auto }
}

const edgeSum = (
  query: StyleQuery,
  chain: Chain,
  props: readonly string[]
): { readonly cases: readonly { readonly when: string; readonly term: string }[]; readonly open: readonly OpenCase[] } => {
  let acc: { when: string; term: string }[] = [{ when: everywhere, term: "0.0" }]
  const open: OpenCase[] = []
  for (const prop of props) {
    const dim = sizes(query, chain, 0, prop)
    open.push(...dim.open)
    const next: { when: string; term: string }[] = []
    for (const prev of acc) {
      if (dim.automatic !== never) next.push({ when: and([prev.when, dim.automatic]), term: prev.term })
      for (const c of dim.cases) next.push({ when: and([prev.when, c.when]), term: `(+ ${prev.term} ${c.term})` })
    }
    acc = next.filter(({ when }) => when !== never)
  }
  return { cases: acc, open }
}

const boxAdjusted = (
  query: StyleQuery,
  chain: Chain,
  axis: "x" | "y",
  dim: Sizes,
  boxSizing: ReturnType<typeof keywordSet>,
  subtract: boolean
): { readonly cases: readonly { readonly when: string; readonly term: string }[]; readonly open: readonly OpenCase[] } => {
  const edges =
    axis === "x" ? ["padding-left", "padding-right", "border-left-width", "border-right-width"] : ["padding-top", "padding-bottom", "border-top-width", "border-bottom-width"]
  const edge = edgeSum(query, chain, edges)
  const borderBox = or(boxSizing.cases.filter(({ word }) => word === "border-box").map(({ when }) => when))
  const contentBox = or([boxSizing.unset, ...boxSizing.cases.filter(({ word }) => word === "content-box").map(({ when }) => when)])
  const cases: { when: string; term: string }[] = []
  for (const d of dim.cases) {
    if (subtract) {
      if (contentBox !== never) cases.push({ when: and([d.when, contentBox]), term: d.term })
      if (borderBox !== never) for (const e of edge.cases) cases.push({ when: and([d.when, borderBox, e.when]), term: `(- ${d.term} ${e.term})` })
    } else {
      if (borderBox !== never) cases.push({ when: and([d.when, borderBox]), term: d.term })
      if (contentBox !== never) for (const e of edge.cases) cases.push({ when: and([d.when, contentBox, e.when]), term: `(+ ${d.term} ${e.term})` })
    }
  }
  return { cases: cases.filter(({ when }) => when !== never), open: [...dim.open, ...edge.open, ...boxSizing.open] }
}

/** css/target-size (WCAG 2.5.8): interactive controls must be at least 24x24 CSS px unless exempt. */
export const checkTargetSize = async (world: StyleWorld, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const targets = world.markup.elements.filter(isInteractive)
  for (const element of targets) {
    const chains = world.chains(element)
    const site = { file: element.file, line: element.line, subject: describe(element) }
    if (chains === undefined) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot check target size of ${describe(element)}: too many ancestor chains.` })
      continue
    }
    let reported = false
    for (const chain of chains) {
      const environment = new Environment()
      const query = new StyleQuery(world, environment, "rest")
      const display = keywordSet(query, chain, "display")
      const hidden = or(display.cases.filter(({ word }) => hiddenDisplays.has(word)).map(({ when }) => when))
      const isReplaced = replacedControls.has(element.tag.toLowerCase())
      const inlineExempt = isReplaced ? never : or([display.unset, ...display.cases.filter(({ word }) => inlineExemptDisplays.has(word)).map(({ when }) => when)])
      const active = and([`(not ${hidden})`, `(not ${inlineExempt})`])
      if (active === never) {
        out.pass(element.file)
        continue
      }
      const boxSizing = keywordSet(query, chain, "box-sizing")
      const wRaw = sizes(query, chain, 0, "width")
      const hRaw = sizes(query, chain, 0, "height")
      const wMin = sizes(query, chain, 0, "min-width")
      const hMin = sizes(query, chain, 0, "min-height")
      const wAdj = boxAdjusted(query, chain, "x", wRaw, boxSizing, false)
      const hAdj = boxAdjusted(query, chain, "y", hRaw, boxSizing, false)
      const wEff = effectiveDimension({ ...wRaw, cases: wAdj.cases, open: wAdj.open }, wMin)
      const hEff = effectiveDimension({ ...hRaw, cases: hAdj.cases, open: hAdj.open }, hMin)
      const tooSmall = or([
        ...wEff.cases.map(({ when, term }) => and([active, when, `(< ${term} 24.0)`])),
        ...hEff.cases.map(({ when, term }) => and([active, when, `(< ${term} 24.0)`])),
      ])
      if (tooSmall !== never) {
        const decision = await decide(solve, environment, [tooSmall])
        const unsupported = unsupportedText(environment)
        if (decision.status === "sat" && unsupported === undefined) {
          out.report({
            ...site,
            severity: "error",
            message: `Interactive target ${describe(element)} can render smaller than 24x24 CSS px (WCAG 2.5.8).`,
            witness: JSON.stringify({ element: describe(element), environment: decision.witness }),
          })
          reported = true
          break
        }
        if (decision.status === "unknown" || (decision.status === "sat" && unsupported !== undefined)) {
          out.report({
            ...site,
            severity: "inconclusive",
            message: `Cannot decide target size of ${describe(element)}: ${decision.status === "unknown" ? decision.reason : `it depends on ${unsupported}`}.`,
          })
          reported = true
          break
        }
      }
      const openCases = [...wEff.open, ...hEff.open, ...display.open]
      if (openCases.length > 0) {
        out.report({ ...site, severity: "inconclusive", message: `Cannot decide target size of ${describe(element)}: ${openCases[0]!.reason}.` })
        reported = true
        break
      }
      // If both width and height have explicit guaranteed >= 24px (or no open case), pass.
      if (wEff.auto !== everywhere && hEff.auto !== everywhere) {
        out.pass(element.file)
      } else if (wEff.cases.length > 0 || hEff.cases.length > 0) {
        out.pass(element.file)
      }
    }
    if (!reported && chains.length === 0) out.pass(element.file)
  }
  return out
}

const lineHeightTerms = (
  query: StyleQuery,
  chain: Chain,
  fonts: Sizes
): { readonly cases: readonly { readonly when: string; readonly term: string }[]; readonly open: readonly OpenCase[] } => {
  const lh = query.value(chain, 0, "line-height", true)
  const cases: { when: string; term: string }[] = []
  const open: OpenCase[] = [...lh.open, ...fonts.open]
  if (lh.unset !== never) for (const font of fonts.cases) cases.push({ when: and([lh.unset, font.when]), term: `(* 1.2 ${font.term})` })
  const units = viewportUnits(query)
  for (const item of lh.cases) {
    const text = cssText(item.tokens)
    const typed = typedValue("line-height", text) as { readonly type?: string; readonly value?: unknown } | undefined
    if (text.toLowerCase() === "normal" || typed?.type === "normal") {
      for (const font of fonts.cases) cases.push({ when: and([item.when, font.when]), term: `(* 1.2 ${font.term})` })
      continue
    }
    if (typed?.type === "number" && typeof typed.value === "number") {
      const factor = decimal(typed.value)
      if (factor !== undefined) {
        for (const font of fonts.cases) cases.push({ when: and([item.when, font.when]), term: `(* ${factor} ${font.term})` })
        continue
      }
    }
    const plain = lengthTerm(typed?.type === "length" ? typed.value : typed, units)
    if (plain !== undefined) {
      cases.push({ when: item.when, term: plain })
      continue
    }
    const withFont = fonts.cases.map((font) => {
      const term = typed?.type === "length" ? lengthTerm(typed.value, { ...units, em: font.term }) : undefined
      return term === undefined ? undefined : { when: and([item.when, font.when]), term }
    })
    if (withFont.length > 0 && withFont.every((x) => x !== undefined)) cases.push(...(withFont as { when: string; term: string }[]))
    else open.push({ when: item.when, reason: `line-height '${text}' depends on unmodeled layout` })
  }
  return { cases: cases.filter(({ when }) => when !== never), open }
}

/** css/text-spacing-clip (WCAG 1.4.12 / 1.4.4): fixed clipping box cannot hold text at 1.5x line-height or 200% font resize. */
export const checkTextSpacingClip = async (world: StyleWorld, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const candidates = world.markup.elements.filter((el) => el.kind === "host" && !["html", "head", "script", "style", "svg"].includes(el.tag.toLowerCase()) && hasTextContent(el))
  for (const element of candidates) {
    const chains = world.chains(element)
    const site = { file: element.file, line: element.line, subject: describe(element) }
    if (chains === undefined) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot check text-spacing clipping of ${describe(element)}: too many ancestor chains.` })
      continue
    }
    let reported = false
    for (const chain of chains) {
      const environment = new Environment()
      const query = new StyleQuery(world, environment, "rest")
      const overflowY = keywordSet(query, chain, "overflow-y")
      const overflowX = keywordSet(query, chain, "overflow-x")
      const clipsY = or(overflowY.cases.filter(({ word }) => clipOverflows.has(word)).map(({ when }) => when))
      const clipsX = or(overflowX.cases.filter(({ word }) => clipOverflows.has(word)).map(({ when }) => when))
      if (clipsY === never && clipsX === never) {
        if (overflowY.open.length === 0 && overflowX.open.length === 0) continue
        out.report({ ...site, severity: "inconclusive", message: `Cannot decide overflow clipping of ${describe(element)}: ${(overflowY.open[0] ?? overflowX.open[0])!.reason}.` })
        reported = true
        break
      }
      const boxSizing = keywordSet(query, chain, "box-sizing")
      const fonts = fontSizes(query, chain, 0)
      const hRaw = sizes(query, chain, 0, "height")
      const hMax = sizes(query, chain, 0, "max-height")
      const hCap = combineSizes([...boxAdjusted(query, chain, "y", hRaw, boxSizing, true).cases, ...boxAdjusted(query, chain, "y", hMax, boxSizing, true).cases], smaller)
      const wRaw = sizes(query, chain, 0, "width")
      const wMax = sizes(query, chain, 0, "max-width")
      const wCap = combineSizes([...boxAdjusted(query, chain, "x", wRaw, boxSizing, true).cases, ...boxAdjusted(query, chain, "x", wMax, boxSizing, true).cases], smaller)
      const lines = lineHeightTerms(query, chain, fonts)
      const spacingViolation = or(clipsY === never ? [] : hCap.flatMap((h) => fonts.cases.map((f) => and([clipsY, h.when, f.when, `(< ${h.term} (* 1.5 ${f.term}))`]))))
      const resizeViolation = or(
        clipsY === never
          ? []
          : hCap.flatMap((h) => fonts.cases.flatMap((f) => lines.cases.map((l) => and([clipsY, h.when, f.when, l.when, `(< ${h.term} (* 2.0 ${larger(l.term, f.term)}))`]))))
      )
      const xViolation = or(clipsX === never ? [] : wCap.flatMap((w) => fonts.cases.map((f) => and([clipsX, w.when, f.when, `(< ${w.term} (* 2.0 ${f.term}))`]))))
      const checkFormula = async (formula: string, label: string): Promise<"error" | "inconclusive" | "ok"> => {
        if (formula === never) return "ok"
        const decision = await decide(solve, environment, [formula])
        const unsupported = unsupportedText(environment)
        if (decision.status === "sat" && unsupported === undefined) {
          out.report({
            ...site,
            severity: "error",
            message: `${describe(element)} clips text under ${label}.`,
            witness: JSON.stringify({ element: describe(element), criterion: label, environment: decision.witness }),
          })
          return "error"
        }
        if (decision.status === "unknown" || (decision.status === "sat" && unsupported !== undefined)) {
          out.report({
            ...site,
            severity: "inconclusive",
            message: `Cannot decide text-spacing clipping of ${describe(element)}: ${decision.status === "unknown" ? decision.reason : `it depends on ${unsupported}`}.`,
          })
          return "inconclusive"
        }
        return "ok"
      }
      const r1 = await checkFormula(spacingViolation, "WCAG 1.4.12 text spacing (line-height: 1.5)")
      if (r1 !== "ok") {
        reported = true
        break
      }
      const r2 = await checkFormula(resizeViolation, "WCAG 1.4.4 200% text resize")
      if (r2 !== "ok") {
        reported = true
        break
      }
      const r3 = await checkFormula(xViolation, "WCAG 1.4.4 / 1.4.12 horizontal clipping under resize or spacing")
      if (r3 !== "ok") {
        reported = true
        break
      }
      const open = [...hRaw.open, ...hMax.open, ...wRaw.open, ...wMax.open, ...lines.open]
      if (open.length > 0 && (clipsY !== never || clipsX !== never)) {
        out.report({ ...site, severity: "inconclusive", message: `Cannot decide text-spacing clipping of ${describe(element)}: ${open[0]!.reason}.` })
        reported = true
        break
      }
      out.pass(element.file)
    }
    if (!reported && chains.length === 0) out.pass(element.file)
  }
  return out
}
