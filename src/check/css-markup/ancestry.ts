// The possible ancestors of an element, through the components that render it.
import { transparent, type MarkupElement, type MarkupProject } from "../../extract/css-markup/model"

/** `open` stands for elements that the project does not show. */
export type Link = MarkupElement | "open"
/** The element and then its ancestors, from the inside to the outside. A chain that ends with `open` has an unknown outside. */
export type Chain = readonly Link[]

const maxChains = 24
const maxDepth = 120

/** Every possible chain of an element. Undefined means that there are too many. */
export const chainsOf = (markup: MarkupProject, start: MarkupElement): readonly Chain[] | undefined => {
  const out: Chain[] = []
  let steps = 0
  const walk = (element: MarkupElement, stack: readonly MarkupElement[], chain: Chain): boolean => {
    steps += 1
    if (steps > 4000 || out.length > maxChains) return false
    if (chain.length > maxDepth || stack.length > 24) {
      out.push([...chain, "open"])
      return true
    }
    const { parent } = element
    if (parent === undefined) {
      if (markup.pages.has(element.owner)) {
        out.push(chain)
        return true
      }
      // The root of a component: continue at the element that renders this component.
      const caller = stack.at(-1)
      if (caller !== undefined) return walk(caller, stack.slice(0, -1), chain)
      const uses = markup.uses.get(element.owner) ?? []
      // A recursive component adds only ancestors that are already possible.
      const outside = uses.filter((use) => use.owner !== element.owner)
      if (outside.length === 0) {
        out.push([...chain, "open"])
        return true
      }
      return outside.every((use) => walk(use, [], chain))
    }
    if (parent.kind === "host") return walk(parent, stack, [...chain, parent])
    if (parent.kind === "slot" || parent.target === transparent) return walk(parent, stack, chain)
    const slots = parent.target === undefined ? [] : (markup.slots.get(parent.target) ?? [])
    if (slots.length === 0) return walk(parent, stack, [...chain, "open"])
    return slots.every((slot) => walk(slot, [...stack, parent], chain))
  }
  return walk(start, [], [start]) && out.length <= maxChains ? out : undefined
}

export const describe = (element: MarkupElement): string => {
  const id = element.attributes.get("id")
  const first = element.classes.parts[0]?.names[0]
  return `<${element.tag}${id === undefined ? "" : `#${id}`}${first === undefined ? "" : `.${first.slice(first.lastIndexOf("#") + 1)}`}> at ${element.file}:${element.line}`
}
