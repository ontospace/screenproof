// Match typed selectors against one static JSX tree. An undefined result depends on content that the source does not fix.
import type { SelectorComponent } from "lightningcss"
import { andTruth, negateTruth, orTruth, type Truth } from "../../../extract/css/media"

export interface CssMatchNode {
  readonly tag: string
  readonly classes: readonly string[]
  readonly elemId?: string
  readonly parentIndex?: number
  /** Attributes by their HTML name. An undefined value is an expression. */
  readonly attributes: ReadonlyMap<string, string | undefined>
  /** The attributes, or the presence of the element, depend on runtime values. */
  readonly dynamic: boolean
  /** An expression supplies more children. */
  readonly open: boolean
}

type Components = readonly SelectorComponent[]
const combinators = new Set<string>(["child", "descendant", "next-sibling", "later-sibling"])

const nested = (component: SelectorComponent): readonly Components[] | undefined =>
  component.type === "pseudo-class" && (component.kind === "is" || component.kind === "where" || component.kind === "not" || component.kind === "has")
    ? component.selectors
    : undefined

export const supportedSelector = (components: Components): boolean =>
  components.every((component) => {
    if (component.type === "combinator") return combinators.has(component.value)
    if (component.type !== "pseudo-class") return ["type", "universal", "class", "id", "attribute"].includes(component.type)
    // A state such as :hover or a position such as :nth-child() gives an undefined match.
    return nested(component)?.every(supportedSelector) ?? true
  })

/** The document elements above the root of every JSX tree. Other elements can be between the body and the root. */
const body = -1
const html = -2

/** One statement about the page around a JSX root, such as "an ancestor outside the root matches this selector". */
export type OuterRelation = "ancestor" | "parent" | "next-sibling" | "later-sibling"
/** The answer for one statement. Every element of the tree shares it, and undefined leaves it open. */
export type OuterOracle = (relation: OuterRelation, selector: Components) => Truth

const anywhere = (components: Components): boolean => components.every(({ type }) => type === "universal")
const usesScope = (components: Components): boolean => components.some((part) => part.type === "pseudo-class" && part.kind === "scope")

export class TreeMatcher {
  constructor(
    private readonly tree: readonly CssMatchNode[],
    private readonly outer: OuterOracle
  ) {}

  /** Whether an element outside the root has this relation to the root and matches the selector. */
  private outside(relation: OuterRelation, components: Components, scope: number | undefined): Truth {
    // The rest of a relative selector starts at its scope, and a scope in the tree has no descendant outside the root.
    if (scope !== undefined && scope >= 0 && usesScope(components)) return false
    if (relation === "parent" && anywhere(components)) return true
    if (relation === "ancestor" && [body, html].some((index) => this.complex(components, components.length - 1, index, scope) === true)) return true
    return this.outer(relation, components)
  }

  /** How a rule reaches the elements around the root: always on the root element or the body, or only when a statement holds. */
  around(components: Components): { readonly html: boolean; readonly body: boolean; readonly other: Truth } {
    const at = (index: number): boolean => this.complex(components, components.length - 1, index, undefined) === true
    const only =
      components.length === 1 &&
      components.every((part) => (part.type === "type" && ["html", "body"].includes(part.name.toLowerCase())) || (part.type === "pseudo-class" && part.kind === "root"))
    return { html: at(html), body: at(body), other: only || anywhere(components) ? false : this.outer("ancestor", components) }
  }

  private parent(index: number): number | undefined {
    if (index === html) return undefined
    return index === body ? html : (this.tree[index]!.parentIndex ?? body)
  }

  private ancestors(index: number): readonly number[] {
    const out: number[] = []
    for (let at = this.parent(index); at !== undefined; at = this.parent(at)) out.push(at)
    return out
  }

  private simple(component: SelectorComponent, index: number, scope: number | undefined): Truth {
    if (component.type === "universal") return true
    const inner = nested(component)
    if (inner !== undefined && component.type === "pseudo-class") {
      if (component.kind === "has") return orTruth(inner.map((item) => this.has(item, index)))
      const any = orTruth(inner.map((item) => this.complex(item, item.length - 1, index, scope)))
      return component.kind === "not" ? negateTruth(any) : any
    }
    if (component.type === "pseudo-class")
      return component.kind === "root" ? index === html : component.kind === "scope" ? index === (scope ?? html) : component.kind === "host" ? false : undefined
    // The source of a component does not contain the classes and attributes of the page around it.
    if (index < 0) return component.type === "type" ? component.name.toLowerCase() === (index === html ? "html" : "body") : undefined
    const node = this.tree[index]!
    if (component.type === "type") return component.name.toLowerCase() === node.tag.toLowerCase()
    if (component.type === "class") return node.classes.includes(component.name)
    if (component.type === "id") return component.name === node.elemId
    if (component.type !== "attribute") return undefined
    const name = component.name.toLowerCase()
    if (!node.attributes.has(name)) return false
    const value = node.attributes.get(name)
    if (value === undefined || !component.operation) return value === undefined ? undefined : true
    // Some HTML attributes compare without case, so a different case leaves the match open.
    if (component.operation.operator !== "equal") return undefined
    return value === component.operation.value || (value.toLowerCase() === component.operation.value.toLowerCase() ? undefined : false)
  }

  private siblings(index: number, later: boolean): { readonly nodes: readonly number[]; readonly certain: boolean } {
    const parent = this.parent(index)
    if (index < 0 || parent === undefined || parent < 0) return { nodes: [], certain: false }
    const before = this.tree.flatMap((node, at) => (node.parentIndex === parent && at < index ? [at] : []))
    return { nodes: later ? before : before.slice(-1), certain: !this.tree[parent]!.open && before.every((at) => !this.tree[at]!.dynamic) }
  }

  private complex(components: Components, end: number, index: number, scope: number | undefined): Truth {
    let at = end
    const parts: Truth[] = []
    for (let part = components[at]; part !== undefined && part.type !== "combinator"; part = components[--at]) parts.push(this.simple(part, index, scope))
    const own = andTruth(parts)
    const relation = components[at]
    if (own === false || relation?.type !== "combinator") return own
    const rest = (next: number): Truth => this.complex(components, at - 1, next, scope)
    const prefix = components.slice(0, at)
    if (relation.value === "descendant") {
      const known = orTruth(
        this.ancestors(index)
          .filter((next) => index < 0 || next >= 0)
          .map(rest)
      )
      return andTruth([own, index < 0 || known === true ? known : orTruth([known, this.outside("ancestor", prefix, scope)])])
    }
    const parent = this.parent(index)
    if (relation.value === "child") return andTruth([own, parent === undefined ? false : index >= 0 && parent === body ? this.outside("parent", prefix, scope) : rest(parent)])
    if (index >= 0 && parent === body && (relation.value === "next-sibling" || relation.value === "later-sibling"))
      return andTruth([own, this.outside(relation.value, prefix, scope)])
    const { nodes, certain } = this.siblings(index, relation.value === "later-sibling")
    const found = orTruth(nodes.map(rest))
    return andTruth([own, certain ? found : undefined])
  }

  /** Each candidate is an element of the tree that can have the scope element as an ancestor or an earlier sibling. */
  private has(relative: Components, scope: number): Truth {
    const components: Components = usesScope(relative) ? relative : [{ type: "pseudo-class", kind: "scope" }, { type: "combinator", value: "descendant" }, ...relative]
    const found = orTruth(
      this.tree.map((node, index): Truth => {
        if (index === scope) return false
        const match = this.complex(components, components.length - 1, index, scope)
        return match === true && node.dynamic ? undefined : match
      })
    )
    if (found !== false) return found
    const inside = (index: number): boolean => index === scope || this.ancestors(index).includes(scope)
    const sideways = components.some((part) => part.type === "combinator" && part.value.endsWith("-sibling"))
    return sideways || scope < 0 || this.tree.some((node, index) => inside(index) && (node.open || (node.dynamic && index !== scope))) ? undefined : false
  }

  matches(components: Components, index: number): Truth {
    return this.complex(components, components.length - 1, index, undefined)
  }
}
