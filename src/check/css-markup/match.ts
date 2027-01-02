// Three-valued selector matching of one element in one chain of ancestors.
import type { SelectorComponent } from "lightningcss"
import type { Cond, MarkupElement } from "../../extract/css-markup/model"
import type { Environment, Truth } from "../css/environment"
import { compounds } from "../css/selectors"
import type { Chain, Link } from "./ancestry"

export const never = "never"
export const everywhere = "(not never)"
/** Formula builders that drop constant parts. */
export const and = (items: readonly string[]): string => {
  const rest = [...new Set(items)].filter((item) => item !== everywhere)
  return rest.includes(never) ? never : rest.length === 0 ? everywhere : rest.length === 1 ? rest[0]! : `(and ${rest.join(" ")})`
}
export const or = (items: readonly string[]): string => {
  const rest = [...new Set(items)].filter((item) => item !== never)
  return rest.includes(everywhere) ? everywhere : rest.length === 0 ? never : rest.length === 1 ? rest[0]! : `(or ${rest.join(" ")})`
}
export const not = (item: string): string => (item === never ? everywhere : item === everywhere ? never : `(not ${item})`)

export const yes: Truth = { yes: everywhere, no: never }
export const no: Truth = { yes: never, no: everywhere }
/** Neither part holds, so an unknown match never supports a finding and never excludes one. */
export const unknown: Truth = { yes: never, no: never }
const exact = (term: string): Truth => ({ yes: term, no: not(term) })
const all = (items: readonly Truth[]): Truth => ({ yes: and(items.map((item) => item.yes)), no: or(items.map((item) => item.no)) })
const some = (items: readonly Truth[]): Truth => ({ yes: or(items.map((item) => item.yes)), no: and(items.map((item) => item.no)) })
const inverse = ({ yes: positive, no: negative }: Truth): Truth => ({ yes: negative, no: positive })

export const lowerCond = (environment: Environment, condition: Cond): string => {
  switch (condition.kind) {
    case "true":
      return everywhere
    case "atom":
      return environment.fact(condition.name)
    case "equals":
      return environment.equals(condition.name, condition.value, condition.domain)
    case "not":
      return not(lowerCond(environment, condition.of))
    case "and":
      return and(condition.of.map((item) => lowerCond(environment, item)))
    case "or":
      return or(condition.of.map((item) => lowerCond(environment, item)))
  }
}

export interface MatchContext {
  readonly environment: Environment
  /** Classes that component users pass, and classes that scripts add. */
  readonly forwarded: ReadonlySet<string>
  readonly added: ReadonlySet<string>
  /** The name of a stylesheet class in the markup model. */
  readonly className: (name: string) => string
  /** Whether states such as `:hover` can hold. At rest they do not. */
  readonly states: "rest" | "any"
}

const states = new Set(["hover", "active", "focus", "focus-visible", "focus-within", "visited", "target", "target-within", "fullscreen", "autofill", "user-valid", "user-invalid"])

const attributeTruth = (element: MarkupElement, name: string, test: (value: string) => boolean | undefined): Truth => {
  if (!element.attributes.has(name)) return element.spread ? unknown : no
  const value = element.attributes.get(name)
  const result = value === undefined ? undefined : test(value)
  return result === undefined ? unknown : result ? yes : no
}

const classTruth = (context: MatchContext, element: MarkupElement, name: string): Truth => {
  const key = context.className(name)
  const { parts, open, forwards } = element.classes
  const present = or(parts.filter(({ names }) => names.includes(key)).map(({ when }) => lowerCond(context.environment, when)))
  const more = open !== undefined || (forwards === true && context.forwarded.has(key)) || context.added.has(key)
  return more ? { yes: present, no: never } : exact(present)
}

const attribute = (element: MarkupElement, component: Extract<SelectorComponent, { type: "attribute" }>): Truth => {
  const { name, operation } = component
  return attributeTruth(element, name.toLowerCase(), (value) => {
    if (operation === undefined || operation === null) return true
    if (operation.caseSensitivity !== undefined && operation.caseSensitivity !== "case-sensitive") return undefined
    const expected = operation.value
    switch (operation.operator) {
      case "equal":
        return value === expected
      case "includes":
        return value.split(/\s+/).includes(expected)
      case "dash-match":
        return value === expected || value.startsWith(`${expected}-`)
      case "prefix":
        return expected !== "" && value.startsWith(expected)
      case "suffix":
        return expected !== "" && value.endsWith(expected)
      case "substring":
        return expected !== "" && value.includes(expected)
      default:
        return undefined
    }
  })
}

const componentTruth = (context: MatchContext, chain: Chain, at: number, element: MarkupElement, component: SelectorComponent): Truth => {
  switch (component.type) {
    case "universal":
      return yes
    case "type":
      return component.name.toLowerCase() === element.tag.toLowerCase() ? yes : no
    case "class":
      return classTruth(context, element, component.name)
    case "id":
      return attributeTruth(element, "id", (value) => value === component.name)
    case "attribute":
      return component.name.toLowerCase() === "class" || component.name.toLowerCase() === "style" ? unknown : attribute(element, component)
    case "pseudo-element":
      return no
    case "pseudo-class":
      break
    default:
      return unknown
  }
  const { kind } = component
  if (kind === "is" || kind === "where") return some(component.selectors.map((selector) => matches(context, chain, selector, at)))
  if (kind === "not") return inverse(some(component.selectors.map((selector) => matches(context, chain, selector, at))))
  if (kind === "root") return element.tag === "html" ? yes : no
  if (kind === "any-link" || kind === "link") return ["a", "area"].includes(element.tag) ? attributeTruth(element, "href", () => true) : no
  if (kind === "disabled" || kind === "checked") return attributeTruth(element, kind, () => true)
  if (states.has(kind)) return context.states === "rest" ? no : unknown
  return unknown
}

const compoundTruth = (context: MatchContext, chain: Chain, at: number, link: Link, components: readonly SelectorComponent[]): Truth =>
  link === "open" ? unknown : all(components.map((component) => componentTruth(context, chain, at, link, component)))

/** Whether `selector` matches the element at position `at` of the chain. */
export const matches = (context: MatchContext, chain: Chain, selector: readonly SelectorComponent[], at = 0): Truth => {
  const parts = compounds(selector)
  const walk = (part: number, position: number): Truth => {
    const link = chain[position]
    if (link === undefined) return no
    const own = compoundTruth(context, chain, position, link, parts[part]!.components)
    if (part === 0 || own.no === everywhere) return own
    const { combinator } = parts[part]!
    if (combinator === "child") {
      const outer = chain[position + 1]
      return all([own, outer === "open" ? unknown : walk(part - 1, position + 1)])
    }
    if (combinator === "descendant") {
      const outer: Truth[] = []
      for (let next = position + 1; next < chain.length; next += 1) outer.push(chain[next] === "open" ? unknown : walk(part - 1, next))
      return all([own, outer.length === 0 ? no : some(outer)])
    }
    // Siblings: only the absence of every candidate is certain, because branches of the program decide which ones exist.
    if (link === "open" || link.parent === undefined) return all([own, link !== "open" && link.tag === "html" ? no : unknown])
    const before = link.parent.children.slice(0, link.parent.children.indexOf(link)).reverse()
    const candidates = before.map((sibling) => (sibling.kind === "host" ? compoundTruth(context, chain, position, sibling, parts[part - 1]!.components) : unknown))
    if (chain.at(-1) !== "open") {
      // A page has all its elements, in this order.
      const near = combinator === "next-sibling" ? candidates.slice(0, 1) : candidates
      const found = near.length === 0 ? no : some(near)
      return all([own, part === 1 ? found : { yes: never, no: found.no }])
    }
    // A repeated element is its own sibling.
    const repeated = compoundTruth(context, chain, position, link, parts[part - 1]!.components)
    return all([own, { yes: never, no: and([...candidates, repeated].map((item) => item.no)) }])
  }
  return walk(parts.length - 1, at)
}
