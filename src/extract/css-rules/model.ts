// The project model of the `css/*` rules: one sheet for each entry stylesheet, with typed conditions and source positions.
import type { CssSelector, CssSite, CssSource, Declaration, FontFaceRule, KeyframesRule, StyleRule, Stylesheets } from "../../lang/css/model"
import { sourceStructure, type SourceDeclaration, type SourceRule } from "../../lang/css/positions"
import type { CompiledSource } from "../../lang/scss/origin"
import { isIdent, isSymbol, matchingEnd, tokenizeCss, topLevelIndex, trimCss, type CssToken } from "../../lang/css/tokens"
import { parseStylesheets } from "../css/syntax"
import { contextConditions, readCondition, type CssCondition } from "./conditions"

export type { CssCondition } from "./conditions"

/** One authored `@media`, `@container`, or `@supports` rule. `chain` holds the enclosing conditions and ends with its own. */
export interface ConditionSite extends CssSite {
  readonly chain: readonly CssCondition[]
}

/** One `@property` registration. */
export interface PropertyRegistration extends CssSite {
  readonly name: string
  readonly syntax?: string
  readonly inherits?: boolean
  readonly initial?: readonly CssToken[]
}

/** A style rule with the typed conditions of its context. */
export interface CssRule {
  readonly rule: StyleRule
  readonly conditions: readonly CssCondition[]
}

/** One declaration under one selector of its rule. This is the unit of the cascade. */
export interface StyleEntry extends CssRule {
  readonly selector: CssSelector
  readonly declaration: Declaration
}

/** A `var()` reference. `guards` are the names whose absence makes the browser read this fallback. */
export interface VariableUse {
  readonly name: string
  readonly fallback: boolean
  readonly guards: readonly string[]
}

/** One entry stylesheet with its imports, in cascade order. Two sheets have no known order between them. */
export interface CssSheet {
  readonly entry: string
  readonly files: readonly string[]
  readonly rules: readonly CssRule[]
  readonly entries: readonly StyleEntry[]
  readonly keyframes: readonly (KeyframesRule & { readonly conditions: readonly CssCondition[] })[]
  readonly fonts: readonly (FontFaceRule & { readonly conditions: readonly CssCondition[] })[]
  /** Constructs that the parser could not place in the cascade. */
  readonly issues: Stylesheets["issues"]
}

export interface CssProject {
  readonly sheets: readonly CssSheet[]
  readonly conditions: readonly ConditionSite[]
  readonly registrations: readonly PropertyRegistration[]
  /** Files that name a cascade layer. A file that loads first sets the order of its layers. */
  readonly layerFiles: ReadonlySet<string>
  /** The stylesheet snapshot holds every stylesheet that the project can load. */
  readonly closed: boolean
  /** The first file outside the stylesheets whose text contains a name. */
  readonly mentionedIn: (name: string) => string | undefined
}

export interface CssProjectInput {
  /** CSS text with the authored position of each line, from `readProjectStyles`. */
  readonly sources: readonly CompiledSource[]
  readonly closed: boolean
  readonly others: readonly { readonly path: string; readonly text: string }[]
}

const queried = new Set(["media", "container", "supports"])

type Place = (line: number) => CssSite

const readSites = (at: Place, rules: readonly SourceRule[], chain: readonly CssCondition[], out: ConditionSite[]): void => {
  for (const rule of rules) {
    const own = rule.kind === "at-rule" && queried.has(rule.name) ? [...chain, readCondition(rule.name, rule.prelude)] : chain
    if (own !== chain) out.push({ ...at(rule.line), chain: own })
    readSites(at, rule.rules, own, out)
  }
}

const namesLayer = (rules: readonly SourceRule[]): boolean =>
  rules.some(
    (rule) =>
      (rule.kind === "at-rule" && (rule.name === "layer" || (rule.name === "import" && tokenizeCss(rule.prelude).some((token) => isIdent(token, "layer"))))) ||
      namesLayer(rule.rules)
  )

const descriptor = (rule: SourceRule, name: string): SourceDeclaration | undefined => rule.declarations.findLast((item) => item.name.toLowerCase() === name)

const readRegistrations = (at: Place, rules: readonly SourceRule[], out: PropertyRegistration[]): void => {
  for (const rule of rules) {
    readRegistrations(at, rule.rules, out)
    if (rule.kind !== "at-rule" || rule.name !== "property") continue
    const syntax = descriptor(rule, "syntax")?.value[0]
    const inherits = descriptor(rule, "inherits")?.value[0]?.value
    const initial = descriptor(rule, "initial-value")?.value
    out.push({
      ...at(rule.line),
      name: rule.prelude.trim(),
      ...(syntax?.kind === "string" ? { syntax: syntax.value } : {}),
      ...(inherits === undefined ? {} : { inherits: inherits === "true" }),
      ...(initial === undefined ? {} : { initial }),
    })
  }
}

/** Read stylesheets as one cascade, in order. */
export const combinedSheet = (sources: readonly CssSource[], all: readonly CssSource[], entry: string): CssSheet => {
  const sheet = parseStylesheets(sources, all)
  const rules = sheet.rules.map((rule) => ({ rule, conditions: contextConditions(rule) }))
  return {
    entry,
    files: [...new Set([...sources.map(({ filePath }) => filePath), ...sheet.rules.map((rule) => rule.file), ...sheet.keyframes.map((rule) => rule.file)])],
    rules,
    entries: rules.flatMap(({ rule, conditions }) => rule.selector.flatMap((selector) => rule.declarations.map((declaration) => ({ rule, conditions, selector, declaration })))),
    keyframes: sheet.keyframes.map((rule) => ({ ...rule, conditions: contextConditions(rule) })),
    fonts: (sheet.fonts ?? []).map((rule) => ({ ...rule, conditions: contextConditions(rule) })),
    issues: sheet.issues,
  }
}

/** Build the model. A stylesheet that another one imports is a part of the importing sheet only. */
export const buildCssProject = ({ sources, closed, others }: CssProjectInput): CssProject => {
  const sheets = sources.map((source) => combinedSheet([source], sources, source.filePath))
  const imported = new Set(sheets.flatMap((sheet) => sheet.files.filter((file) => file !== sheet.entry)))
  const conditions: ConditionSite[] = []
  const registrations: PropertyRegistration[] = []
  const layerFiles = new Set<string>()
  for (const { filePath, source, origin } of sources) {
    const at: Place = origin?.site ?? ((line) => ({ file: filePath, line }))
    const { rules } = sourceStructure(source)
    if (namesLayer(rules)) layerFiles.add(filePath)
    readSites(at, rules, [], conditions)
    readRegistrations(at, rules, registrations)
  }
  return {
    sheets: sheets.filter((sheet) => !imported.has(sheet.entry)),
    conditions,
    registrations,
    layerFiles,
    closed,
    mentionedIn: (name) => others.find((file) => file.text.includes(name))?.path,
  }
}

/** Every `var()` reference of a value, with the references inside fallbacks. */
export const variableUses = (tokens: readonly CssToken[], guards: readonly string[] = []): readonly VariableUse[] => {
  const out: VariableUse[] = []
  for (let i = 0; i < tokens.length; i += 1) {
    if (!isIdent(tokens[i], "var") || tokens[i + 1]?.gap === true || !isSymbol(tokens[i + 1], "(")) continue
    const end = matchingEnd(tokens, i + 1)
    if (end < 0) break
    const body = tokens.slice(i + 2, end)
    const comma = topLevelIndex(body, 0, (token) => isSymbol(token, ","))
    const name = trimCss(comma < 0 ? body : body.slice(0, comma))[0]
    if (name?.kind === "ident" && name.value.startsWith("--")) {
      out.push({ name: name.value, fallback: comma >= 0, guards })
      if (comma >= 0) out.push(...variableUses(body.slice(comma + 1), [...guards, name.value]))
    }
    i = end
  }
  return out
}
