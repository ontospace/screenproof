// Typed conditions of at-rules, read by the CSS adapters.
import type { ContainerCondition, MediaQuery, Rule, SupportsCondition } from "lightningcss"
import { cssEngine, encodeCss } from "../../lang/css/engine"
import { singlePrecisionSafe } from "../../lang/css/exact"
import type { CssContext, MediaCondition, OpaqueCondition } from "../../lang/css/model"
import { parseMediaCondition } from "../../lang/css/stylesheet"
import { isSymbol, tokenizeCss } from "../../lang/css/tokens"

/** One condition that must hold before a rule applies. `precise` is false when the parser can have changed a number. */
export type CssCondition =
  | { readonly kind: "media"; readonly text: string; readonly queries: readonly MediaQuery[]; readonly precise: boolean }
  | { readonly kind: "container"; readonly text: string; readonly name?: string; readonly condition?: ContainerCondition; readonly precise: boolean }
  | { readonly kind: "supports"; readonly text: string; readonly condition: SupportsCondition }
  /** A condition without a typed reading, such as `@scope`, `@starting-style`, or a query that the parser rejects. */
  | { readonly kind: "opaque"; readonly text: string }

const conditionRules = new Map<string, Rule | undefined>()

/** Parse `@name prelude{}` and keep the one typed rule. */
const typedRule = (text: string): Rule | undefined => {
  if (conditionRules.has(text)) return conditionRules.get(text)
  const found: Rule[] = []
  try {
    cssEngine()?.transform({ filename: "condition.css", code: encodeCss(`${text}{}`), visitor: { StyleSheet: (sheet) => void found.push(...sheet.rules) } })
  } catch {
    found.length = 0
  }
  if (conditionRules.size >= 2048) conditionRules.clear()
  const rule = found.length === 1 ? found[0] : undefined
  conditionRules.set(text, rule)
  return rule
}

/** The parser folds CSS math into 32-bit numbers, so the authored value of a calculation is lost. */
const exactNumbers = (text: string): boolean =>
  singlePrecisionSafe(text) && !tokenizeCss(text).some((token, index, all) => mathFunctions.has(token.value.toLowerCase()) && isSymbol(all[index + 1], "("))
const mathFunctions = new Set(["calc", "min", "max", "clamp", "round", "mod", "rem", "hypot", "abs", "sign", "pow", "sqrt", "exp", "log"])

const mediaCondition = ({ text, queries, valid, precise }: MediaCondition): CssCondition =>
  valid ? { kind: "media", text: `@media ${text}`, queries, precise: precise !== false && exactNumbers(text) } : { kind: "opaque", text: `@media ${text}` }

/** Read the condition of one `@media`, `@container`, or `@supports` rule from its authored prelude. */
export const readCondition = (name: string, prelude: string): CssCondition => {
  const text = `@${name} ${prelude}`.trim()
  if (name === "media") return mediaCondition(parseMediaCondition(prelude))
  const rule = typedRule(text)
  if (rule?.type === "supports") return { kind: "supports", text, condition: rule.value.condition }
  if (rule?.type !== "container") return { kind: "opaque", text }
  const { condition, name: container } = rule.value
  return {
    kind: "container",
    text,
    precise: exactNumbers(prelude),
    ...(container === undefined || container === null ? {} : { name: container }),
    ...(condition === undefined || condition === null ? {} : { condition }),
  }
}

const opaqueCondition = ({ text, supports }: OpaqueCondition): CssCondition => {
  if (supports !== undefined) return { kind: "supports", text, condition: supports }
  const name = "@container "
  return text.startsWith(name) ? readCondition("container", text.slice(name.length)) : { kind: "opaque", text }
}

/** Every condition of a rule context. The rule applies when all of them hold. */
export const contextConditions = (context: CssContext): readonly CssCondition[] => [...context.media.map(mediaCondition), ...context.opaque.map(opaqueCondition)]
