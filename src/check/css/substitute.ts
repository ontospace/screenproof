// Replace `var()` by the values that the cascade can supply, each with its environments.
import type { CssProject } from "../../extract/css-rules/model"
import type { CssSelector } from "../../lang/css/model"
import { isIdent, isSymbol, matchingEnd, topLevelIndex, trimCss, type CssToken } from "../../lang/css/tokens"
import { wideKeyword, winners, type SheetIndex, type Winner } from "./cascade"
import { both, negate, type Environment } from "./environment"

export interface ValueCase {
  readonly when: string
  readonly value: readonly CssToken[]
}
export interface Substitution {
  readonly cases: readonly ValueCase[]
  /** Environments in which the value has no known text. */
  readonly open: readonly { readonly when: string; readonly reason: string }[]
}

/** The root element without attributes. Inherited values come from it when the rule's own element sets none. */
export const rootElement: CssSelector = {
  text: ":root",
  specificity: [0, 1, 0],
  components: [
    { type: "type", name: "html" },
    { type: "pseudo-class", kind: "root" },
  ],
}

/** The winners on the element, then the winners on the root element where the element sets nothing. */
export const inheritedWinners = (index: SheetIndex, property: string, selector: CssSelector, environment: Environment): readonly Winner[] => {
  const own = winners(index, property, selector, environment)
  const unset = own.map(({ entry }) => negate(environment.applies(entry.conditions)))
  return [...own, ...winners(index, property, rootElement, environment).map(({ entry, when }) => ({ entry, when: both([when, ...unset]) }))]
}

const limit = 64

/** Expand every reference. `project` tells whether another element defines a name. */
export const substitute = (
  project: CssProject,
  index: SheetIndex,
  selector: CssSelector,
  environment: Environment,
  tokens: readonly CssToken[],
  active: readonly string[] = []
): Substitution => {
  const at = tokens.findIndex((token, i) => isIdent(token, "var") && isSymbol(tokens[i + 1], "("))
  if (at < 0) return { cases: [{ when: negate("never"), value: tokens }], open: [] }
  const end = matchingEnd(tokens, at + 1)
  const body = tokens.slice(at + 2, end)
  const comma = topLevelIndex(body, 0, (token) => isSymbol(token, ","))
  const name = trimCss(comma < 0 ? body : body.slice(0, comma))[0]?.value ?? ""
  const everywhere = negate("never")
  if (active.includes(name)) return { cases: [], open: [{ when: everywhere, reason: `'${name}' depends on itself` }] }
  const list = inheritedWinners(index, name, selector, environment)
  const cases: ValueCase[] = []
  const open: { readonly when: string; readonly reason: string }[] = []
  const join = (when: string, { cases: found, open: unknown }: Substitution): void => {
    cases.push(...found.map((item) => ({ when: both([when, item.when]), value: item.value })))
    open.push(...unknown.map((item) => ({ when: both([when, item.when]), reason: item.reason })))
  }
  for (const { entry, when } of list) {
    if (wideKeyword(entry.declaration.value) !== undefined) open.push({ when, reason: `'${name}' uses the keyword '${wideKeyword(entry.declaration.value)}'` })
    else join(when, substitute(project, index, selector, environment, trimCss(entry.declaration.value), [...active, name]))
  }
  const unset = both(list.map(({ entry }) => negate(environment.applies(entry.conditions))))
  const elsewhere = project.sheets.some((sheet) =>
    sheet.entries.some((entry) => entry.declaration.property === name && !list.some((winner) => winner.entry.declaration === entry.declaration))
  )
  if (comma >= 0 && !elsewhere) join(unset, substitute(project, index, selector, environment, trimCss(body.slice(comma + 1)), active))
  else open.push({ when: unset, reason: elsewhere ? `the element tree decides the value of '${name}'` : `'${name}' has no definition` })
  // The text around this reference can hold more references.
  const out: ValueCase[] = []
  for (const item of cases) {
    const rest = substitute(project, index, selector, environment, [...tokens.slice(0, at), ...item.value, ...tokens.slice(end + 1)], active)
    out.push(...rest.cases.map((next) => ({ when: both([item.when, next.when]), value: next.value })))
    open.push(...rest.open.map((next) => ({ when: both([item.when, next.when]), reason: next.reason })))
    if (out.length > limit) return { cases: [], open: [{ when: everywhere, reason: `more than ${limit} values are possible` }] }
  }
  return { cases: out, open }
}
