// Selector specificity from the typed selector.
import type { SelectorComponent } from "lightningcss"

export type Specificity = readonly [number, number, number]
export const zeroSpecificity: Specificity = [0, 0, 0]
export const compareSpecificity = (a: Specificity, b: Specificity): number => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]
export const addSpecificity = (a: Specificity, b: Specificity): Specificity => [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
export const maxSpecificity = (items: readonly Specificity[]): Specificity => items.reduce((best, item) => (compareSpecificity(item, best) > 0 ? item : best), zeroSpecificity)

/** The selector lists inside a functional pseudo-class or pseudo-element. */
const nestedLists = (component: SelectorComponent): readonly (readonly SelectorComponent[])[] => {
  if ("selectors" in component && Array.isArray(component.selectors)) return component.kind === "host" ? [component.selectors] : component.selectors
  if ("selector" in component && Array.isArray(component.selector)) return [component.selector as SelectorComponent[]]
  return "of" in component && Array.isArray(component.of) ? (component.of as SelectorComponent[][]) : []
}

const componentSpecificity = (component: SelectorComponent): Specificity => {
  switch (component.type) {
    case "id":
      return [1, 0, 0]
    case "class":
    case "attribute":
      return [0, 1, 0]
    case "type":
      return [0, 0, 1]
    case "pseudo-class": {
      if (component.kind === "where") return zeroSpecificity
      const inner = maxSpecificity(nestedLists(component).map(selectorSpecificity))
      return ["is", "not", "has", "any"].includes(component.kind) ? inner : addSpecificity([0, 1, 0], inner)
    }
    case "pseudo-element":
      return addSpecificity([0, 0, 1], maxSpecificity(nestedLists(component).map(selectorSpecificity)))
    default:
      return zeroSpecificity
  }
}

export const selectorSpecificity = (components: readonly SelectorComponent[]): Specificity =>
  components.reduce<Specificity>((sum, component) => addSpecificity(sum, componentSpecificity(component)), zeroSpecificity)
