// Selector text, nesting, and namespaces over the typed lightningcss selector.
import type { SelectorComponent } from "lightningcss"
import { cssEngine, encodeCss, type TypedStyleSheet } from "./engine"
import type { CssSelector } from "./model"
import { addSpecificity, maxSpecificity, selectorSpecificity } from "./specificity"
import { componentValues, cssText, isSymbol, splitCss, type CssToken } from "./tokens"

export const htmlNamespace = "http://www.w3.org/1999/xhtml"

/** Declared `@namespace` prefixes of one file. The empty key is the default namespace. */
export type Namespaces = ReadonlyMap<string, string>

const isNesting = (component: SelectorComponent): boolean => component.type === "nesting"

// lightningcss stores the one compound selector of `:host()` without a list around it.
const mapLists = (component: SelectorComponent, map: (selector: readonly SelectorComponent[]) => SelectorComponent[]): SelectorComponent => {
  if (component.type === "pseudo-class" && component.kind === "host") return component.selectors ? { ...component, selectors: map(component.selectors) } : component
  if ("selectors" in component && Array.isArray(component.selectors))
    return { ...component, selectors: (component.selectors as SelectorComponent[][]).map(map) } as SelectorComponent
  if ("selector" in component && Array.isArray(component.selector)) return { ...component, selector: map(component.selector as SelectorComponent[]) } as SelectorComponent
  if ("of" in component && Array.isArray(component.of)) return { ...component, of: (component.of as SelectorComponent[][]).map(map) } as SelectorComponent
  return component
}

const replaceNesting = (components: readonly SelectorComponent[], replacement: SelectorComponent): SelectorComponent[] =>
  components.map((component) => (isNesting(component) ? replacement : mapLists(component, (inner) => replaceNesting(inner, replacement))))

const usesNesting = (components: readonly SelectorComponent[]): boolean => JSON.stringify(components).includes('"type":"nesting"')

/** Resolve namespace prefixes to their URLs. The HTML namespace adds no constraint.
 * A default namespace also limits a compound without a type selector, except inside a pseudo-class. */
const resolveNamespaces = (components: readonly SelectorComponent[], namespaces: Namespaces, missing: (prefix: string) => void, nested = false): SelectorComponent[] => {
  const fallback = namespaces.get("")
  const out: SelectorComponent[] = []
  let compound: SelectorComponent[] = []
  let explicit = false
  const flush = (): void => {
    const typed = compound.some(({ type }) => type === "type" || type === "universal")
    const implied = !nested && compound.length > 0 && !compound.some(isNesting)
    if (!explicit && (typed || implied) && fallback !== undefined && fallback !== htmlNamespace) out.push({ type: "namespace", kind: "named", prefix: fallback })
    out.push(...compound)
    compound = []
    explicit = false
  }
  for (const component of components) {
    if (component.type === "combinator") {
      flush()
      out.push(component)
    } else if (component.type === "namespace") {
      explicit = true
      if (component.kind === "none") compound.push(component)
      if (component.kind !== "named") continue
      const url = namespaces.get(component.prefix)
      if (url === undefined) missing(component.prefix)
      if (url !== htmlNamespace) compound.push({ type: "namespace", kind: "named", prefix: url ?? component.prefix })
    } else compound.push(mapLists(component, (inner) => resolveNamespaces(inner, namespaces, missing, true)))
  }
  flush()
  return out
}

const nestedText = (tokens: readonly CssToken[], parents: readonly CssSelector[]): string => {
  const parent = parents.length === 1 ? parents[0]!.text : `:is(${parents.map(({ text }) => text).join(", ")})`
  const present = tokens.some((token) => isSymbol(token, "&"))
  const text = cssText(tokens.map((token) => (isSymbol(token, "&") ? { ...token, text: parent } : token)))
  return present ? text : `${parent} ${text}`
}

/** Apply CSS Nesting. A leading `&` becomes each parent in turn and keeps the specificity of `:is(parents)`. */
const resolveNesting = (components: readonly SelectorComponent[], text: string, parents: readonly CssSelector[]): readonly CssSelector[] => {
  const list = parents.map((parent) => [...parent.components])
  const rest = components.slice(1)
  if (components[0] !== undefined && isNesting(components[0]) && !usesNesting(rest)) {
    const specificity = addSpecificity(maxSpecificity(parents.map((parent) => parent.specificity)), selectorSpecificity(rest))
    return list.map((parent, index) => ({
      text: parents.length === 1 ? text : text.replace(`:is(${parents.map((item) => item.text).join(", ")})`, parents[index]!.text),
      components: [...parent, ...rest],
      specificity,
    }))
  }
  const resolved = replaceNesting(components, { type: "pseudo-class", kind: "is", selectors: list })
  return [{ text, components: resolved, specificity: selectorSpecificity(resolved) }]
}

export interface SelectorScope {
  readonly parents?: readonly CssSelector[]
  readonly namespaces: Namespaces
  readonly missing: (prefix: string) => void
}

/** Build the resolved selectors of one rule from its typed list and authored prelude. */
export const readSelectors = (list: readonly (readonly SelectorComponent[])[], prelude: string | undefined, scope: SelectorScope): readonly CssSelector[] => {
  const tokens = prelude === undefined ? undefined : componentValues(prelude)
  const parts = tokens === undefined ? [] : splitCss(tokens, (token) => isSymbol(token, ","))
  return list.flatMap((raw, index): readonly CssSelector[] => {
    const part = parts.length === list.length ? parts[index]! : undefined
    const components = resolveNamespaces(raw, scope.namespaces, scope.missing)
    const text = part === undefined ? (prelude ?? printSelector(raw)) : scope.parents === undefined ? cssText(part) : nestedText(part, scope.parents)
    if (scope.parents !== undefined) return resolveNesting(components, text, scope.parents)
    const resolved = usesNesting(components)
      ? replaceNesting(components, { type: "pseudo-class", kind: "where", selectors: [[{ type: "pseudo-class", kind: "root" }]] })
      : components
    return [{ text, components: resolved, specificity: selectorSpecificity(resolved) }]
  })
}

const combinators: Readonly<Record<string, string>> = { child: " > ", descendant: " ", "next-sibling": " + ", "later-sibling": " ~ " }

/** A readable label for a selector without authored text. It is never parsed again. */
export const printSelector = (components: readonly SelectorComponent[]): string =>
  components
    .map((component) => {
      if (component.type === "combinator") return combinators[component.value] ?? ` ${component.value} `
      if (component.type === "class") return `.${component.name}`
      if (component.type === "id") return `#${component.name}`
      if (component.type === "type") return component.name
      if (component.type === "universal") return "*"
      if (component.type === "attribute") return `[${component.name}]`
      if (component.type === "nesting") return "&"
      if (component.type === "namespace") return ""
      const name = "name" in component && typeof component.name === "string" ? component.name : component.kind
      const inner =
        "selectors" in component && Array.isArray(component.selectors) && component.kind !== "host"
          ? `(${(component.selectors as SelectorComponent[][]).map(printSelector).join(", ")})`
          : ""
      return `${component.type === "pseudo-element" ? "::" : ":"}${name}${inner}`
    })
    .join("")

/** Parse a selector list outside a stylesheet. The result is undefined for invalid text. */
export const parseSelectors = (text: string): readonly CssSelector[] | undefined => {
  const rules: TypedStyleSheet["rules"] = []
  try {
    cssEngine()?.transform({ filename: "selector.css", code: encodeCss(`${text}{}`), visitor: { StyleSheet: (sheet) => void rules.push(...sheet.rules) } })
  } catch {
    return undefined
  }
  const rule = rules[0]
  if (rules.length !== 1 || rule?.type !== "style" || rule.value.rules?.length || rule.value.declarations?.declarations?.length) return undefined
  return readSelectors(rule.value.selectors, text, { namespaces: new Map(), missing: () => undefined })
}
