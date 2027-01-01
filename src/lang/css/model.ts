// The stylesheet model shared by the cascade, layout, motion, and contrast checks.
import type { MediaQuery, SelectorComponent, SupportsCondition } from "lightningcss"
import type { Specificity } from "./specificity"
import type { CssToken } from "./tokens"

export interface CssSource {
  readonly filePath: string
  readonly source: string
  readonly media?: string
}

export interface CssSite {
  readonly file: string
  readonly line: number
}

export interface Declaration extends CssSite {
  readonly property: string
  readonly value: readonly CssToken[]
  readonly important: boolean
  readonly order: number
}

/** One media query list. An unreadable list has `valid: false` and no truth value. */
export interface MediaCondition {
  readonly text: string
  readonly queries: readonly MediaQuery[]
  readonly valid: boolean
  /** False when the parser can have rounded a number that `text` does not show. */
  readonly precise?: boolean
}

/** A condition that needs runtime evidence, such as `@container` or `@supports`. */
export interface OpaqueCondition {
  readonly text: string
  readonly supports?: SupportsCondition
}

export interface CssContext {
  readonly media: readonly MediaCondition[]
  readonly entry?: string
  readonly opaque: readonly OpaqueCondition[]
  readonly layer: readonly number[]
}

/** One complex selector with nesting and namespace prefixes already resolved. */
export interface CssSelector {
  readonly text: string
  readonly components: readonly SelectorComponent[]
  readonly specificity: Specificity
}

export interface StyleRule extends CssSite, CssContext {
  readonly selector: readonly CssSelector[]
  readonly declarations: readonly Declaration[]
}

export interface FontFaceRule extends CssSite, CssContext {
  readonly declarations: readonly Declaration[]
}

export interface AnimationFrame {
  readonly offsets: readonly string[]
  readonly declarations: readonly Declaration[]
}

export interface KeyframesRule extends CssSite, CssContext {
  readonly name: string
  readonly frames: readonly AnimationFrame[]
  readonly order: number
}

/** One @property rule. Without an initial value the property starts as the guaranteed-invalid value. */
export interface RegisteredProperty {
  readonly inherits: boolean
  readonly initial?: readonly CssToken[]
}

export interface Stylesheets {
  readonly rules: readonly StyleRule[]
  readonly keyframes: readonly KeyframesRule[]
  readonly issues: readonly (CssSite & { readonly message: string })[]
  readonly registeredProperties: ReadonlyMap<string, RegisteredProperty>
  readonly fonts?: readonly FontFaceRule[]
}
