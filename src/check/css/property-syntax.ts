// css/property-syntax: each value of a registered custom property matches the grammar of its @property rule.
import { lexer } from "css-tree"
import { variableUses, type CssProject, type PropertyRegistration } from "../../extract/css-rules/model"
import { typedValue } from "../../lang/css/declaration"
import { cssText, isSymbol, type CssToken } from "../../lang/css/tokens"
import { wideKeyword } from "./cascade"
import { Verdicts, type CssVerdicts } from "./solver"

type Match = "match" | "mismatch" | "unknown"

const matchSyntax = (syntax: string, value: readonly CssToken[]): Match => {
  const text = cssText(value)
  try {
    if (lexer.match(syntax, text).error === null) return "match"
  } catch {
    return "unknown"
  }
  if (syntax.trim() === "<color>" && typedValue("color", text) !== undefined) return "match"
  // A newer function can be valid in a browser and unknown to this grammar.
  return value.some((token) => isSymbol(token, "(")) ? "unknown" : "mismatch"
}

export const checkPropertySyntax = (project: CssProject): CssVerdicts => {
  const out = new Verdicts()
  const registrations = Map.groupBy(project.registrations, ({ name }) => name)
  const syntaxes = new Map<string, PropertyRegistration>()
  for (const [name, list] of registrations) {
    for (const registration of list) {
      const { file, line, syntax, inherits, initial } = registration
      const site = { file, line, subject: name }
      const missing = syntax === undefined ? "syntax" : inherits === undefined ? "inherits" : initial === undefined && syntax.trim() !== "*" ? "initial-value" : undefined
      if (missing !== undefined) {
        out.report({
          ...site,
          severity: "error",
          message: `The @property rule of '${name}' has no valid '${missing}' descriptor, so browsers ignore the rule.`,
          witness: JSON.stringify({ property: name, missing }),
        })
        continue
      }
      const result = initial === undefined || syntax!.trim() === "*" ? "match" : variableUses(initial).length > 0 ? "mismatch" : matchSyntax(syntax!, initial)
      if (result === "match") {
        out.pass(file)
        syntaxes.set(name, registration)
      } else if (result === "unknown")
        out.report({ ...site, severity: "inconclusive", message: `Cannot match the initial value '${cssText(initial!)}' of '${name}' against '${syntax}'.` })
      else
        out.report({
          ...site,
          severity: "error",
          message: `The initial value '${cssText(initial!)}' of '${name}' does not match its syntax '${syntax}', so browsers ignore the @property rule.`,
          witness: JSON.stringify({ property: name, syntax, value: cssText(initial!) }),
        })
    }
  }
  const declarations = new Set(project.sheets.flatMap((sheet) => sheet.rules).flatMap(({ rule }) => rule.declarations))
  for (const { property, value, file, line } of declarations) {
    const syntax = syntaxes.get(property)?.syntax
    if (syntax === undefined) continue
    const site = { file, line, subject: property }
    if (new Set(registrations.get(property)!.map((item) => item.syntax)).size > 1) {
      out.report({ ...site, severity: "inconclusive", message: `'${property}' has several @property rules with different syntaxes.` })
      continue
    }
    const text = cssText(value)
    const result = syntax.trim() === "*" || wideKeyword(value) !== undefined ? "match" : variableUses(value).length > 0 ? "unknown" : matchSyntax(syntax, value)
    if (result === "match") out.pass(file)
    else if (result === "unknown") out.report({ ...site, severity: "inconclusive", message: `Cannot match '${property}: ${text}' against '${syntax}' without its computed value.` })
    else
      out.report({
        ...site,
        severity: "error",
        message: `'${text}' does not match the syntax '${syntax}' of '${property}'. The property uses its inherited or initial value instead.`,
        witness: JSON.stringify({ property, syntax, value: text }),
      })
  }
  return out
}
