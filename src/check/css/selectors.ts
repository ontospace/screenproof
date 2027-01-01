// Containment of selectors: every element that one selector matches, the other one matches too.
import type { SelectorComponent } from "lightningcss"

interface Compound {
  /** The combinator between the previous compound and this one. */
  readonly combinator?: string
  readonly components: readonly SelectorComponent[]
}

export const compounds = (components: readonly SelectorComponent[]): readonly Compound[] => {
  const out: { combinator?: string; components: SelectorComponent[] }[] = [{ components: [] }]
  for (const component of components) {
    if (component.type === "combinator") out.push({ combinator: component.value, components: [] })
    else out.at(-1)!.components.push(component)
  }
  return out
}

const keys = new WeakMap<SelectorComponent, string>()
export const componentKey = (component: SelectorComponent): string => {
  const known = keys.get(component)
  if (known !== undefined) return known
  const key = JSON.stringify(component)
  keys.set(component, key)
  return key
}

const pseudoStart = (components: readonly SelectorComponent[]): number => {
  const at = components.findIndex(({ type }) => type === "pseudo-element")
  return at < 0 ? components.length : at
}

/** The pseudo-element part of the last compound. Two selectors with different parts never style the same box. */
export const pseudoElement = (components: readonly SelectorComponent[]): string => {
  const last = compounds(components).at(-1)!.components
  return last.slice(pseudoStart(last)).map(componentKey).join("")
}

const alternatives = (component: SelectorComponent): readonly (readonly SelectorComponent[])[] =>
  component.type === "pseudo-class" && (component.kind === "is" || component.kind === "where") ? component.selectors : []

const matchesCompound = (general: readonly SelectorComponent[], specific: readonly Compound[], at: number): boolean => {
  const subject = specific[at]!.components
  const known = new Set(subject.slice(0, pseudoStart(subject)).map(componentKey))
  return general
    .slice(0, pseudoStart(general))
    .every(
      (component) =>
        component.type === "universal" || known.has(componentKey(component)) || alternatives(component).some((selector) => matchesFrom(compounds(selector), specific, at))
    )
}

/** Match `general` with its last compound at position `at` of `specific`. */
const matchesFrom = (general: readonly Compound[], specific: readonly Compound[], at: number): boolean => {
  const last = general.at(-1)!
  if (!matchesCompound(last.components, specific, at)) return false
  const rest = general.slice(0, -1)
  if (rest.length === 0) return true
  const direct = last.combinator === "child" || last.combinator === "next-sibling"
  const allowed =
    last.combinator === "child"
      ? ["child"]
      : last.combinator === "descendant"
        ? ["child", "descendant"]
        : last.combinator === "next-sibling"
          ? ["next-sibling"]
          : ["next-sibling", "later-sibling"]
  for (let i = at; i > 0 && allowed.includes(specific[i]!.combinator ?? ""); i -= 1) {
    if (matchesFrom(rest, specific, i - 1)) return true
    if (direct) return false
  }
  return false
}

/** Whether `general` matches every element that `specific` matches. A false result only means that this is not proved. */
export const covers = (general: readonly SelectorComponent[], specific: readonly SelectorComponent[]): boolean => {
  if (pseudoElement(general) !== pseudoElement(specific)) return false
  const target = compounds(specific)
  return matchesFrom(compounds(general), target, target.length - 1)
}

/** Whether `general` matches the subject of `specific` or one of the ancestors that `specific` names. */
export const coversAncestor = (general: readonly SelectorComponent[], specific: readonly SelectorComponent[]): boolean => {
  if (pseudoElement(general) !== "") return covers(general, specific)
  const target = compounds(specific)
  for (let i = target.length - 1; i >= 0; i -= 1) {
    if (matchesFrom(compounds(general), target, i)) return true
    const { combinator } = target[i]!
    // Siblings share the ancestors, but a sibling is not an ancestor.
    if (combinator !== "child" && combinator !== "descendant") return false
  }
  return false
}

const rootNames = new Set(["html"])
/** The selector matches the root element, or every element. */
export const matchesRoot = (components: readonly SelectorComponent[]): boolean =>
  components.every(
    (component) =>
      component.type === "universal" ||
      (component.type === "type" && rootNames.has(component.name.toLowerCase())) ||
      (component.type === "pseudo-class" && (component.kind === "root" || alternatives(component).some(matchesRoot)))
  )

/** One component that an element must have, to index selectors. It is absent when the selector allows several. */
export const indexKey = (components: readonly SelectorComponent[]): string | undefined => {
  const last = compounds(components).at(-1)!.components
  const first = last.slice(0, pseudoStart(last)).find((component) => component.type !== "universal" && alternatives(component).length === 0)
  return first === undefined ? undefined : componentKey(first)
}

export const subjectKeys = (components: readonly SelectorComponent[]): readonly string[] => compounds(components).at(-1)!.components.map(componentKey)
