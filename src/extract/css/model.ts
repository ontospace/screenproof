import { visitCascade, type Cascade, type StyleAnchor, type StyledRule } from "./cascade"
import { describeMedia, type MediaEnvironment, type MediaModel } from "./media"
import { describeFacts } from "./selectors"
import type { CssSite, Stylesheets } from "./syntax"
import { StyleValues } from "./values"

export type CssRuleKind = "contrast" | "motion" | "focus"
export interface CssCaseSite extends CssSite {
  readonly selector: string
  readonly environment: string
  readonly match: string
  /** The scheme that the user prefers in this case. */
  readonly colorScheme?: MediaEnvironment["colorScheme"]
}

export interface CssIncomplete extends CssSite {
  readonly rule: CssRuleKind
  readonly selector?: string
  readonly environment?: string
  readonly colorScheme?: MediaEnvironment["colorScheme"]
  readonly message: string
}

export const caseId = ({ file, line, selector }: CssCaseSite): string => `${file}:${line} (${selector})`

export interface ModelingOptions {
  readonly knownFileOrder: boolean
  readonly maxStates: number
  readonly sharedCustomProperties: Readonly<Record<string, string>>
  readonly signal?: AbortSignal
}

export interface ModelInput {
  readonly rules: readonly StyledRule[]
  readonly sheet: Stylesheets
  readonly media: MediaModel
  readonly options: ModelingOptions
}

export type Modeled<T> = { readonly kind: "case"; readonly case: T } | { readonly kind: "incomplete"; readonly issue: CssIncomplete }

export const lowerCases = <T>(
  kind: CssRuleKind,
  input: ModelInput,
  anchors: readonly StyleAnchor[],
  evaluate: (styles: StyleValues, cascade: Cascade, site: CssCaseSite) => T | string | undefined
): readonly Modeled<T>[] => {
  const { rules, sheet, media, options } = input
  const estimates: Modeled<T>[] = []
  const report = (site: CssSite, message: string, details = {}): Modeled<T> => ({
    kind: "incomplete",
    issue: { rule: kind, ...site, message, ...details },
  })
  for (const issue of sheet.issues) estimates.push(report({ file: issue.file, line: issue.line }, issue.message))
  if (anchors.length === 0 || sheet.issues.length > 0) return estimates

  if (media.exceeded) {
    estimates.push(report({ file: anchors[0]!.rule.file, line: anchors[0]!.rule.line }, "Media condition partition exceeded the configured state budget."))
    return estimates
  }
  let remaining = options.maxStates * 4
  for (const [anchorIndex, anchor] of anchors.entries()) {
    const { file, line } = anchor.rule
    const { selector } = anchor
    if (options.signal?.aborted || remaining <= 0) {
      estimates.push(report({ file, line }, options.signal?.aborted ? "CSS model evaluation was cancelled." : "CSS cascade exceeded the configured project state budget."))
      break
    }
    for (const [environmentIndex, environment] of media.environments.entries()) {
      const display = describeMedia(environment)
      const { colorScheme } = environment
      const result = visitCascade(
        { rules, sheet, media, environment, anchor: selector, knownFileOrder: options.knownFileOrder },
        (cascade): Modeled<T> | undefined => {
          const matched = cascade.anchorMatched(anchor)
          if (matched.value === false) return undefined
          if (matched.value === undefined) {
            cascade.request(matched)
            return report({ file, line }, matched.reason ?? "Cannot determine the selector match.", { selector: selector.text, environment: display, colorScheme })
          }
          const values = new StyleValues(cascade, options.sharedCustomProperties)
          const { facts, rootFacts } = cascade.input.cell
          const root = describeFacts(rootFacts)
          const match = [describeFacts(facts), root.length === 0 ? "" : `root {${root}}`].filter(Boolean).join(", ")
          const site = { file, line, selector: selector.text, environment: display, match, colorScheme }
          const evaluated = evaluate(values, cascade, site)
          if (typeof evaluated === "string") return report({ file, line }, evaluated, { selector: selector.text, environment: display, colorScheme })
          return evaluated === undefined ? undefined : { kind: "case", case: evaluated }
        },
        Math.min(512, Math.max(1, remaining))
      )
      remaining -= result.explored
      estimates.push(...result.values)
      if (result.exceeded)
        estimates.push(report({ file, line }, "Selector and cascade cases exceeded the evaluation state budget.", { selector: selector.text, environment: display }))
      if (remaining <= 0) {
        if (anchorIndex + 1 < anchors.length || environmentIndex + 1 < media.environments.length)
          estimates.push(report({ file, line }, "CSS cascade exceeded the configured project state budget."))
        return estimates
      }
    }
  }
  return estimates
}
