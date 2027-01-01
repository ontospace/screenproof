// The cascade on one element of the markup, as values with the conditions under which each one wins.
import type { CssProject, CssSheet, StyleEntry } from "../../extract/css-rules/model"
import type { MarkupElement, MarkupProject } from "../../extract/css-markup/model"
import { compareSpecificity } from "../../lang/css/specificity"
import { componentValues, isIdent, isSymbol, matchingEnd, topLevelIndex, trimCss, type CssToken } from "../../lang/css/tokens"
import { comparePriority, isValidDeclaration, settersOf, wideKeyword } from "../css/cascade"
import { Environment, type Truth } from "../css/environment"
import { chainsOf, type Chain } from "./ancestry"
import { and, everywhere, matches, never, not, or, type MatchContext } from "./match"

export interface ValueCase {
  readonly when: string
  /** The property that set the value. It can be a shorthand. */
  readonly property: string
  readonly tokens: readonly CssToken[]
  readonly entry?: StyleEntry
}
export interface OpenCase {
  readonly when: string
  readonly reason: string
}
export interface Values {
  readonly cases: readonly ValueCase[]
  /** No declaration sets the property. */
  readonly unset: string
  readonly open: readonly OpenCase[]
}

interface Scoped {
  readonly sheet: CssSheet
  readonly className: (name: string) => string
  readonly byProperty: ReadonlyMap<string, readonly StyleEntry[]>
}

export const isModuleFile = (path: string): boolean => /\.module\.(?:css|scss|sass)$/i.test(path)
export const classNameIn =
  (sheet: CssSheet) =>
  (name: string): string =>
    isModuleFile(sheet.entry) ? `${sheet.entry}#${name}` : name

const scopedOf = (sheet: CssSheet): Scoped => ({
  sheet,
  className: classNameIn(sheet),
  byProperty: Map.groupBy(sheet.entries, ({ declaration }) => declaration.property),
})

const virtualRoot: MarkupElement = {
  file: "",
  line: 1,
  tag: "html",
  kind: "host",
  owner: "",
  classes: { parts: [] },
  attributes: new Map(),
  spread: false,
  events: new Set(),
  inline: new Map(),
  children: [],
  text: "none",
}

const customLimit = 48

/** The stylesheets of a project beside its markup. */
export class StyleWorld {
  readonly #shared: readonly Scoped[]
  readonly #local = new Map<string, readonly Scoped[]>()
  readonly #pages = new Map<string, readonly Scoped[]>()
  readonly #chains = new Map<MarkupElement, readonly Chain[] | undefined>()

  constructor(
    readonly css: CssProject,
    readonly markup: MarkupProject,
    readonly added: ReadonlySet<string>,
    /** The component that owns each scoped stylesheet. */
    scopes: ReadonlyMap<string, string>,
    readonly pageSheets: ReadonlyMap<string, CssSheet>
  ) {
    this.#shared = css.sheets.filter(({ entry }) => !scopes.has(entry)).map(scopedOf)
    for (const sheet of css.sheets) {
      const owner = scopes.get(sheet.entry)
      if (owner !== undefined) this.#local.set(owner, [...(this.#local.get(owner) ?? []), scopedOf(sheet)])
    }
    for (const [page, sheet] of pageSheets) this.#pages.set(page, [scopedOf(sheet)])
  }

  chains(element: MarkupElement): readonly Chain[] | undefined {
    if (!this.#chains.has(element)) this.#chains.set(element, chainsOf(this.markup, element))
    return this.#chains.get(element)
  }

  sheets(element: MarkupElement): readonly Scoped[] {
    return this.#pages.get(element.owner) ?? [...this.#shared, ...(this.#local.get(element.file) ?? [])]
  }

  /** Every stylesheet of the project, with those that only a page links or contains. */
  all(): readonly CssSheet[] {
    return [...this.css.sheets, ...this.pageSheets.values()]
  }
}

/** One query over the styles of a chain of elements. */
export class StyleQuery {
  constructor(
    readonly world: StyleWorld,
    readonly environment: Environment,
    readonly states: MatchContext["states"] = "rest"
  ) {}

  matches(entry: StyleEntry, className: (name: string) => string, chain: Chain, at = 0): Truth {
    const { markup, added } = this.world
    const context = { environment: this.environment, forwarded: markup.forwarded, added, className, states: this.states }
    return matches(context, chain, entry.selector.components, at)
  }

  /** The conditions of an entry. A condition without a model is neither true nor false. */
  applies(entry: StyleEntry): Truth {
    const out = { yes: [] as string[], no: [] as string[] }
    for (const condition of entry.conditions) {
      const probe = new Environment()
      probe.condition(condition)
      if (probe.unsupported.size > 0) {
        out.yes.push(never)
        continue
      }
      const truth = this.environment.condition(condition)
      out.yes.push(truth.yes)
      out.no.push(truth.no)
    }
    return { yes: and(out.yes), no: or(out.no) }
  }

  /** The winning declarations of `property` on the element at `at`. */
  declared(chain: Chain, at: number, property: string): Values {
    const element = chain[at]
    if (element === undefined || element === "open") return { cases: [], unset: never, open: [{ when: everywhere, reason: "an ancestor is outside the project" }] }
    const found: { readonly entry: StyleEntry; readonly source: Scoped; readonly truth: Truth }[] = []
    const setters = settersOf(property)
    for (const source of this.world.sheets(element))
      for (const name of setters)
        for (const entry of source.byProperty.get(name) ?? []) {
          const match = this.matches(entry, source.className, chain, at)
          if (match.no === everywhere || !isValidDeclaration(entry.declaration.property, entry.declaration.value)) continue
          const condition = this.applies(entry)
          found.push({ entry, source, truth: { yes: and([match.yes, condition.yes]), no: or([match.no, condition.no]) } })
        }
    found.sort((a, b) => comparePriority(b.entry, a.entry))
    const cases: ValueCase[] = []
    const open: OpenCase[] = []
    let rest = everywhere
    const inline = (): void => {
      if (element.inline === undefined) {
        open.push({ when: rest, reason: `an expression sets the inline style of ${element.file}:${element.line}` })
        rest = never
        return
      }
      const name = setters.find((setter) => element.inline!.has(setter))
      const tokens = name === undefined ? undefined : componentValues(element.inline.get(name)!)
      if (name === undefined || tokens === undefined) return
      cases.push({ when: rest, property: name, tokens: trimCss(tokens) })
      rest = never
    }
    let placed = false
    for (const [index, { entry, source, truth }] of found.entries()) {
      if (!placed && !entry.declaration.important) {
        inline()
        placed = true
      }
      if (rest === never) break
      // Two entry stylesheets have no known order.
      const rivals = found
        .slice(index + 1)
        .filter(
          (other) =>
            other.source !== source &&
            other.entry.declaration.important === entry.declaration.important &&
            (other.entry.rule.layer.length > 0 && entry.rule.layer.length > 0
              ? true
              : other.entry.rule.layer.length === entry.rule.layer.length && compareSpecificity(other.entry.selector.specificity, entry.selector.specificity) === 0)
        )
      const contested = or(rivals.map((other) => not(other.truth.no)))
      const { declaration } = entry
      cases.push({ when: and([rest, truth.yes, not(contested)]), property: declaration.property, tokens: trimCss(declaration.value), entry })
      if (contested !== never)
        open.push({
          when: and([rest, truth.yes, contested]),
          reason: `the order of ${declaration.file}:${declaration.line} and ${rivals[0]!.entry.declaration.file}:${rivals[0]!.entry.declaration.line} is not known`,
        })
      const undecided = and([rest, not(truth.yes), not(truth.no)])
      if (truth.no !== not(truth.yes)) open.push({ when: undecided, reason: `it is not known whether '${entry.selector.text}' at ${entry.rule.file}:${entry.rule.line} applies` })
      rest = and([rest, truth.no])
    }
    if (!placed) inline()
    return { cases: cases.filter(({ when }) => when !== never), unset: rest, open: open.filter(({ when }) => when !== never) }
  }

  /** The value of a property with its variables replaced. An inherited property continues at the parent. */
  value(chain: Chain, at: number, property: string, inherited = false): Values {
    const cases: ValueCase[] = []
    const open: OpenCase[] = []
    const unset: string[] = []
    const inherit = (when: string): void => {
      const parent = this.#parent(chain, at, property)
      if (parent === undefined) unset.push(when)
      else if (typeof parent === "string") open.push({ when, reason: parent })
      else {
        const outer = this.value(parent.chain, parent.at, property, true)
        cases.push(...outer.cases.map((item) => ({ ...item, when: and([when, item.when]) })))
        open.push(...outer.open.map((item) => ({ ...item, when: and([when, item.when]) })))
        unset.push(and([when, outer.unset]))
      }
    }
    const declared = this.declared(chain, at, property)
    open.push(...declared.open)
    for (const item of declared.cases) {
      const wide = wideKeyword(item.tokens)
      if (wide === "initial" || (wide === "unset" && !inherited)) unset.push(item.when)
      else if (wide === "inherit" || wide === "unset") inherit(item.when)
      else if (wide !== undefined) open.push({ when: item.when, reason: `'${property}' uses the keyword '${wide}'` })
      else {
        const expanded = this.#expand(chain, at, item.tokens, [])
        cases.push(...expanded.cases.map(({ when, tokens }) => ({ ...item, when: and([item.when, when]), tokens })))
        open.push(...expanded.open.map(({ when, reason }) => ({ when: and([item.when, when]), reason })))
      }
    }
    if (inherited) inherit(declared.unset)
    else unset.push(declared.unset)
    return { cases: cases.filter(({ when }) => when !== never), unset: or(unset), open: open.filter(({ when }) => when !== never) }
  }

  /** The parent for inheritance. After an unknown ancestor, only the root element is known. */
  #parent(chain: Chain, at: number, property: string): { readonly chain: Chain; readonly at: number } | string | undefined {
    const next = chain[at + 1]
    if (next !== undefined && next !== "open") return { chain, at: at + 1 }
    const element = chain[at]
    if (next === undefined || element === undefined || element === "open") return undefined
    // An unknown ancestor matters only when a rule for something other than the root sets the property.
    const onRoot = { chain: [virtualRoot], at: 0 }
    for (const source of this.world.sheets(element))
      for (const name of settersOf(property))
        for (const entry of source.byProperty.get(name) ?? [])
          if (this.matches(entry, source.className, onRoot.chain, 0).no === everywhere && !["body", "html", ":host"].includes(entry.selector.text))
            return `an ancestor outside the component can set '${property}' (${entry.rule.file}:${entry.rule.line})`
    return onRoot
  }

  #expand(
    chain: Chain,
    at: number,
    tokens: readonly CssToken[],
    active: readonly string[]
  ): { readonly cases: readonly { when: string; tokens: readonly CssToken[] }[]; readonly open: readonly OpenCase[] } {
    const start = tokens.findIndex((token, index) => isIdent(token, "var") && isSymbol(tokens[index + 1], "("))
    if (start < 0) return { cases: [{ when: everywhere, tokens }], open: [] }
    const end = matchingEnd(tokens, start + 1)
    const body = tokens.slice(start + 2, end)
    const comma = topLevelIndex(body, 0, (token) => isSymbol(token, ","))
    const name = trimCss(comma < 0 ? body : body.slice(0, comma))[0]?.value ?? ""
    if (active.includes(name) || active.length > 16) return { cases: [], open: [{ when: everywhere, reason: `'${name}' depends on itself` }] }
    const own = this.value(chain, at, name, true)
    const cases: { when: string; tokens: readonly CssToken[] }[] = []
    const open = [...own.open]
    const join = (when: string, value: readonly CssToken[], stack: readonly string[]): void => {
      const next = this.#expand(chain, at, [...tokens.slice(0, start), ...value, ...tokens.slice(end + 1)], stack)
      cases.push(...next.cases.map((item) => ({ when: and([when, item.when]), tokens: item.tokens })))
      open.push(...next.open.map((item) => ({ when: and([when, item.when]), reason: item.reason })))
    }
    for (const item of own.cases) join(item.when, item.tokens, active)
    if (own.unset !== never) {
      if (comma >= 0) join(own.unset, trimCss(body.slice(comma + 1)), [...active, name])
      else open.push({ when: own.unset, reason: `'${name}' has no definition in the stylesheets` })
    }
    return cases.length > customLimit ? { cases: [], open: [{ when: everywhere, reason: `more than ${customLimit} values are possible` }] } : { cases, open }
  }
}
