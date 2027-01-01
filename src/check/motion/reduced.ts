import { isInactiveAnimation, resolvedAnimations } from "../../extract/css/animation-values"
import { indexStyleRules, styleAnchors } from "../../extract/css/cascade"
import { buildMediaModel } from "../../extract/css/media"
import { lowerCases } from "../../extract/css/model"
import { parseCssSelectors, selectorSpecificity } from "../../extract/css/selectors"
import { parseMediaCondition, tokenizeCss, type Declaration, type StyleRule, type Stylesheets } from "../../extract/css/syntax"

export interface MotionStyleRule {
  readonly selector: string
  readonly inReducedMotionMedia: boolean
  readonly important?: boolean
  readonly animation?: string
  readonly animationDurationMs?: number
  readonly animationIterationCount?: number | "infinite"
}

/** Compute the specificity of a selector, recognizing functional pseudo-class selector lists. */
export const computeCssSpecificity = selectorSpecificity

interface ReducedMotionResult {
  readonly neutralized: boolean
  readonly winningRule?: MotionStyleRule
  readonly reason: string
  readonly inconclusive?: boolean
}

export const checkReducedMotionNeutralized = (input: readonly MotionStyleRule[]): ReducedMotionResult => {
  if (input.length === 0) return { neutralized: false, reason: "no animation bindings were provided", inconclusive: true }
  if (
    input.some(
      (rule) =>
        rule === null ||
        typeof rule !== "object" ||
        typeof rule.selector !== "string" ||
        typeof rule.inReducedMotionMedia !== "boolean" ||
        (rule.animation !== undefined && typeof rule.animation !== "string") ||
        (rule.animationDurationMs !== undefined && (!Number.isFinite(rule.animationDurationMs) || rule.animationDurationMs < 0)) ||
        (rule.animationIterationCount !== undefined &&
          rule.animationIterationCount !== "infinite" &&
          (!Number.isFinite(rule.animationIterationCount) || rule.animationIterationCount < 0))
    )
  )
    return { neutralized: false, reason: "a reduced-motion style input is malformed", inconclusive: true }
  let order = 0
  const rules = input.map((rule, i): StyleRule => {
    const file = "animation-style-spec"
    const line = i + 1
    const declarations: Declaration[] = []
    const add = (property: string, value: string): void => {
      declarations.push({ file, line, property, value: tokenizeCss(value), order: order++, important: rule.important === true })
    }
    if (rule.animation !== undefined) add("animation", rule.animation)
    if (rule.animationDurationMs !== undefined) add("animation-duration", `${rule.animationDurationMs}ms`)
    if (rule.animationIterationCount !== undefined) add("animation-iteration-count", String(rule.animationIterationCount))
    return {
      file,
      line,
      selector: parseCssSelectors(rule.selector),
      declarations,
      layer: [],
      opaque: [],
      media: rule.inReducedMotionMedia ? [parseMediaCondition("(prefers-reduced-motion: reduce)")] : [],
    }
  })
  const sheet: Stylesheets = { rules, keyframes: [], issues: [], registeredProperties: new Set() }
  const source = indexStyleRules(sheet)
  const media = buildMediaModel(rules)
  const anchors = styleAnchors(source, (property) => property === "animation")
  const states = lowerCases<{ readonly active: boolean; readonly selector: string }>(
    "motion",
    { rules: source, sheet, media, options: { knownFileOrder: true, maxStates: 2048, sharedCustomProperties: {} } },
    anchors,
    (values, cascade, site) => {
      if (cascade.input.environment.reducedMotion !== "reduce") return undefined
      const entries = resolvedAnimations(values)
      return entries.kind === "unknown"
        ? entries.reason
        : entries.kind === "value"
          ? {
              active: entries.value.some((entry) => !isInactiveAnimation(entry)),
              selector: site.selector,
            }
          : undefined
    }
  )
  const active = states.find((state) => state.kind === "case" && state.case.active)
  if (active?.kind === "case") return { neutralized: false, reason: `'${active.case.selector}' still has a running animation under reduced motion` }
  const incomplete = states.find((state) => state.kind === "incomplete")
  if (incomplete?.kind === "incomplete" || states.length === 0)
    return {
      neutralized: false,
      inconclusive: true,
      reason: incomplete?.kind === "incomplete" ? incomplete.issue.message : "no reachable animation binding to evaluate",
    }
  return { neutralized: true, reason: "the reduced-motion cascade has no running animation in any modeled selector case" }
}
