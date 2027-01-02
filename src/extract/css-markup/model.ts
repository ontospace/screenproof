// Markup as the `css/*` rules read it: elements with conditional classes, for HTML, JSX, Vue and Svelte.
import type { CssSite } from "../../lang/css/model"

/** A condition of the program. Equal names are one variable, so correlated branches stay correlated. */
export type Cond =
  | { readonly kind: "true" }
  | { readonly kind: "atom"; readonly name: string }
  /** `name` is one of several strings. A complete `domain` lists all of them. */
  | { readonly kind: "equals"; readonly name: string; readonly value: string; readonly domain?: readonly string[] }
  | { readonly kind: "not"; readonly of: Cond }
  | { readonly kind: "and" | "or"; readonly of: readonly Cond[] }

export const always: Cond = { kind: "true" }
export const allOf = (items: readonly Cond[]): Cond => {
  const rest = items.filter(({ kind }) => kind !== "true")
  return rest.length === 0 ? always : rest.length === 1 ? rest[0]! : { kind: "and", of: rest }
}

export interface ClassPart {
  readonly when: Cond
  /** A class of a CSS Module is `file#name`. */
  readonly names: readonly string[]
}

export interface ClassValue {
  readonly parts: readonly ClassPart[]
  /** Why the element can have classes that are not in `parts`. */
  readonly open?: string
  /** The element also takes the classes that the users of its component pass. */
  readonly forwards?: true
}

export const noClasses: ClassValue = { parts: [] }
export const mergeClasses = (values: readonly ClassValue[]): ClassValue => {
  const open = values.find((value) => value.open !== undefined)?.open
  return {
    parts: values.flatMap((value) => value.parts),
    ...(open === undefined ? {} : { open }),
    ...(values.some((value) => value.forwards) ? { forwards: true as const } : {}),
  }
}

export interface MarkupElement extends CssSite {
  readonly tag: string
  /** `host` is an element of the page, `component` another component, and `slot` the place of the children that a component receives. */
  readonly kind: "host" | "component" | "slot"
  /** The component of the project that a `component` element renders. It is absent when its source is not in the project. */
  readonly target?: string
  readonly owner: string
  readonly classes: ClassValue
  /** Attributes by their HTML name. An undefined value is an expression. */
  readonly attributes: ReadonlyMap<string, string | undefined>
  /** A spread or a dynamic attribute name can set other attributes. */
  readonly spread: boolean
  /** Names of the DOM events with a handler on this element, in lowercase. */
  readonly events: ReadonlySet<string>
  /** Inline style text by property. It is absent when an expression sets the style. */
  readonly inline?: ReadonlyMap<string, string>
  readonly parent?: MarkupElement
  readonly children: readonly MarkupElement[]
  /** `always` means that the element directly contains visible text in the source. */
  readonly text: "always" | "maybe" | "none"
}

export interface MarkupProject {
  readonly elements: readonly MarkupElement[]
  /** Classes that users of components pass to them. */
  readonly forwarded: ReadonlySet<string>
  /** Elements that render each component of the project. */
  readonly uses: ReadonlyMap<string, readonly MarkupElement[]>
  readonly slots: ReadonlyMap<string, readonly MarkupElement[]>
  /** Stylesheets of each HTML page, in order. */
  readonly pages: ReadonlyMap<string, MarkupPage>
  /** Places that can create markup or classes that this model does not hold. */
  readonly open: readonly (CssSite & { readonly reason: string })[]
}

export interface MarkupPage {
  readonly sheets: readonly { readonly filePath: string; readonly source: string; readonly media?: string }[]
  readonly issues: readonly string[]
}

/** The parts of an element before its children are known. */
export interface Draft extends MarkupElement {
  readonly children: MarkupElement[]
}

export const words = (text: string): readonly string[] => text.split(/\s+/).filter((word) => word !== "")

/** The target of a component that renders only its children, such as a fragment. */
export const transparent = "renders only its children"
