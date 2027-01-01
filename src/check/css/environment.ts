// Lower at-rule conditions to quantifier-free linear arithmetic over one browser environment.
import type { ContainerCondition, MediaCondition, MediaFeatureComparison, MediaFeatureId, MediaFeatureValue, MediaQuery, StyleQuery, SupportsCondition } from "lightningcss"
import type { CssCondition } from "../../extract/css-rules/model"
import { propertyName } from "../../lang/css/declaration"
import { shortestSingle } from "../../lang/css/exact"

/** Kleene truth. A condition applies when `yes` holds. Both parts are false for an unknown feature. */
export interface Truth {
  readonly yes: string
  readonly no: string
}

type Kind =
  | { readonly sort: "length" | "ratio" | "number" | "resolution" }
  | { readonly sort: "enum"; readonly values: readonly string[] }
  | { readonly sort: "unit"; readonly unit: string }

interface Variable {
  readonly name: string
  readonly kind: Kind
  readonly smt: "Real" | "Int" | "Bool"
}

const quote = (name: string): string => `|${name.replaceAll("|", "!").replaceAll("\\", "/")}|`
export const both = (items: readonly string[]): string => (items.length === 0 ? "(not never)" : items.length === 1 ? items[0]! : `(and ${items.join(" ")})`)
export const either = (items: readonly string[]): string => (items.length === 0 ? "never" : items.length === 1 ? items[0]! : `(or ${items.join(" ")})`)
export const negate = (term: string): string => `(not ${term})`

/** An exact decimal literal. The result is undefined when the number has no plain decimal form. */
export const decimal = (value: number): string | undefined => {
  const text = String(Math.abs(shortestSingle(value)))
  if (!Number.isFinite(value) || text.includes("e")) return undefined
  const literal = text.includes(".") ? text : `${text}.0`
  return value < 0 ? `(- ${literal})` : literal
}

const comparisons: Readonly<Record<MediaFeatureComparison, string>> = { equal: "=", "greater-than": ">", "greater-than-equal": ">=", "less-than": "<", "less-than-equal": "<=" }
const pixels: Readonly<Record<string, string>> = { px: "1.0", in: "96.0", cm: "(/ 9600.0 254.0)", mm: "(/ 960.0 254.0)", q: "(/ 240.0 254.0)", pt: "(/ 96.0 72.0)", pc: "16.0" }

/** Media features with one value from a list. The boolean form is false for the values in `falsy`. */
const discrete: Readonly<Record<string, { readonly values: readonly string[]; readonly falsy?: string }>> = {
  "prefers-color-scheme": { values: ["light", "dark"] },
  "prefers-reduced-motion": { values: ["no-preference", "reduce"], falsy: "no-preference" },
  "prefers-reduced-transparency": { values: ["no-preference", "reduce"], falsy: "no-preference" },
  "prefers-reduced-data": { values: ["no-preference", "reduce"], falsy: "no-preference" },
  "prefers-contrast": { values: ["no-preference", "more", "less", "custom"], falsy: "no-preference" },
  "forced-colors": { values: ["none", "active"], falsy: "none" },
  "inverted-colors": { values: ["none", "inverted"], falsy: "none" },
  hover: { values: ["none", "hover"], falsy: "none" },
  pointer: { values: ["none", "coarse", "fine"], falsy: "none" },
  update: { values: ["none", "slow", "fast"], falsy: "none" },
  scripting: { values: ["none", "initial-only", "enabled"], falsy: "none" },
  "overflow-block": { values: ["none", "scroll", "paged"], falsy: "none" },
  "overflow-inline": { values: ["none", "scroll"], falsy: "none" },
  "display-mode": { values: ["browser", "minimal-ui", "standalone", "fullscreen", "picture-in-picture", "window-controls-overlay"] },
}
const gamuts = ["none", "srgb", "p3", "rec2020"]
const mediaTypes = ["screen", "print", "speech"]
/** Media types that CSS defines to match nothing, and media types that do not exist, are false in every environment. */
const allTypes = "all"

interface Box {
  readonly prefix: string
  readonly container: boolean
}
const viewport: Box = { prefix: "", container: false }

type Feature = {
  readonly name: string
  readonly value?: MediaFeatureValue
  readonly operator?: MediaFeatureComparison
}

/** The variables and axioms of one query. The same authored feature always uses the same variables. */
export class Environment {
  readonly #variables = new Map<string, Variable>()
  readonly #axioms: string[] = []
  readonly #strings = new Map<string, { readonly values: string[]; readonly closed: boolean }>()
  /** Constructs without a modeled meaning. They are free in the formula, so only `unsat` is conclusive when one is present. */
  readonly unsupported = new Set<string>()

  private variable(name: string, kind: Kind, smt: Variable["smt"], axiom?: (term: string) => string): string {
    const term = quote(name)
    if (!this.#variables.has(name)) {
      this.#variables.set(name, { name, kind, smt })
      if (axiom !== undefined) this.#axioms.push(axiom(term))
    }
    return term
  }

  private size(name: string): string {
    return this.variable(name, { sort: "length" }, "Real", (term) => `(>= ${term} 0.0)`)
  }

  private choice(name: string, values: readonly string[]): string {
    return this.variable(name, { sort: "enum", values }, "Int", (term) => `(and (>= ${term} 0) (< ${term} ${values.length}))`)
  }

  private flag(name: string): string {
    return this.variable(name, { sort: "enum", values: ["no", "yes"] }, "Bool")
  }

  /** A construct without a model. Its truth is free, but it is never both true and false. */
  private opaque(text: string, note = text): Truth {
    this.unsupported.add(note)
    const yes = this.variable(`${text} is true`, { sort: "enum", values: ["no", "yes"] }, "Bool")
    const no = this.variable(`${text} is false`, { sort: "enum", values: ["no", "yes"] }, "Bool", (term) => negate(both([term, yes])))
    return { yes, no }
  }

  private exact(yes: string): Truth {
    return { yes, no: negate(yes) }
  }

  private length(value: MediaFeatureValue, box: Box): string | undefined {
    if ((value.type === "number" || value.type === "integer") && value.value === 0) return "0.0"
    if (value.type !== "length" || value.value.type !== "value") return undefined
    const { unit, value: amount } = value.value.value
    const literal = decimal(amount)
    if (literal === undefined) return undefined
    const absolute = pixels[unit]
    if (absolute !== undefined) return unit === "px" ? literal : `(* ${literal} ${absolute})`
    const positive = (term: string): string => `(> ${term} 0.0)`
    // Media queries use the initial font size for both units. Container queries use the container and the root element.
    if (unit === "em" || unit === "rem") {
      const name = !box.container ? "initial font size" : unit === "rem" ? "root font size" : `${box.prefix}font size`
      return `(* ${literal} ${this.variable(name, { sort: "length" }, "Real", positive)})`
    }
    if (unit === "vw" || unit === "vh") return `(* (/ ${literal} 100.0) ${this.size(unit === "vw" ? "width" : "height")})`
    return undefined
  }

  private compare(left: string, operator: MediaFeatureComparison, right: string): string {
    return `(${comparisons[operator]} ${left} ${right})`
  }

  private measure(name: string, box: Box): string {
    if (!box.container || (name !== "inline-size" && name !== "block-size")) return this.size(`${box.prefix}${name}`)
    const fresh = !this.#variables.has(`${box.prefix}inline-size`)
    const [inline, block] = [this.size(`${box.prefix}inline-size`), this.size(`${box.prefix}block-size`)]
    const [width, height] = [this.size(`${box.prefix}width`), this.size(`${box.prefix}height`)]
    if (fresh) this.#axioms.push(`(or (and (= ${inline} ${width}) (= ${block} ${height})) (and (= ${inline} ${height}) (= ${block} ${width})))`)
    return name === "inline-size" ? inline : block
  }

  private ranged(feature: Feature, box: Box): string | undefined {
    const { name, value, operator = "equal" } = feature
    const device = name.startsWith("device-") ? "device-" : ""
    if (["width", "height", "inline-size", "block-size", "device-width", "device-height"].includes(name)) {
      const size = this.measure(name, box)
      if (value === undefined) return negate(`(= ${size} 0.0)`)
      const limit = this.length(value, box)
      return limit === undefined ? undefined : this.compare(size, operator, limit)
    }
    if (name === "aspect-ratio" || name === "device-aspect-ratio") {
      if (value === undefined) return undefined
      const ratio = value.type === "ratio" ? value.value : value.type === "number" || value.type === "integer" ? ([value.value, 1] as const) : undefined
      const [over, under] = ratio === undefined ? [] : ratio.map(decimal)
      if (ratio === undefined || ratio[1] <= 0 || ratio[0] < 0 || over === undefined || under === undefined) return undefined
      const height = this.measure(`${device}height`, box)
      // A box without height has no ratio.
      this.#axioms.push(`(> ${height} 0.0)`)
      return this.compare(`(* ${under} ${this.measure(`${device}width`, box)})`, operator, `(* ${over} ${height})`)
    }
    if (box.container) return undefined
    if (name === "resolution" || name === "-webkit-device-pixel-ratio") {
      const density = this.variable("resolution", { sort: "resolution" }, "Real", (term) => `(> ${term} 0.0)`)
      if (value === undefined) return "(not never)"
      if (value.type !== "resolution" && value.type !== "number" && value.type !== "integer") return undefined
      const [amount, unit] = value.type === "resolution" ? [value.value.value, value.value.type] : [value.value, "dppx"]
      const literal = decimal(amount)
      const limit = literal === undefined ? undefined : unit === "dpi" ? `(/ ${literal} 96.0)` : unit === "dpcm" ? `(* ${literal} (/ 254.0 9600.0))` : literal
      return limit === undefined ? undefined : this.compare(density, operator, limit)
    }
    if (name === "color" || name === "color-index" || name === "monochrome") {
      const count = this.variable(name, { sort: "number" }, "Int", (term) => `(>= ${term} 0)`)
      if (value === undefined) return `(> ${count} 0)`
      return (value.type === "integer" || value.type === "number") && Number.isInteger(value.value) && value.value >= 0
        ? `(${comparisons[operator]} ${count} ${value.value})`
        : undefined
    }
    return undefined
  }

  /** A device can have several pointing devices. The primary one is also one of them. */
  private anyInput(name: string, word: string | undefined): string | undefined {
    const primary = name === "any-hover" ? "hover" : "pointer"
    const kinds = discrete[primary]!.values.slice(1)
    const flags = kinds.map((kind) => {
      const fresh = !this.#variables.has(`${name}: ${kind}`)
      const flag = this.flag(`${name}: ${kind}`)
      if (fresh) this.#axioms.push(`(=> (= ${this.choice(primary, discrete[primary]!.values)} ${discrete[primary]!.values.indexOf(kind)}) ${flag})`)
      return flag
    })
    if (word === undefined) return either(flags)
    return word === "none" ? negate(either(flags)) : flags[kinds.indexOf(word)]
  }

  private named(feature: Feature, box: Box): string | undefined {
    const { name, value, operator } = feature
    const word = value?.type === "ident" ? value.value.toLowerCase() : undefined
    if (operator !== undefined) return undefined
    if (name === "orientation") {
      if (value === undefined) return "(not never)"
      const portrait = `(>= ${this.measure("height", box)} ${this.measure("width", box)})`
      return word === "portrait" ? portrait : word === "landscape" ? negate(portrait) : undefined
    }
    if (box.container || (value !== undefined && word === undefined && name !== "grid")) return undefined
    if (name === "any-hover" || name === "any-pointer") return this.anyInput(name, word)
    if (name === "color-gamut") {
      const level = word === undefined ? 1 : gamuts.indexOf(word)
      return level < 1 ? undefined : `(>= ${this.choice(name, gamuts)} ${level})`
    }
    if (name === "dynamic-range" || name === "video-dynamic-range")
      return word === "high" ? this.flag(`${name}: high`) : word === "standard" || word === undefined ? "(not never)" : undefined
    if (name === "grid") {
      const on = value === undefined || ((value.type === "boolean" || value.type === "integer" || value.type === "number") && Number(value.value) === 1)
      const off = value !== undefined && (value.type === "boolean" || value.type === "integer" || value.type === "number") && Number(value.value) === 0
      return on ? this.flag("grid") : off ? negate(this.flag("grid")) : undefined
    }
    const known = discrete[name]
    if (known === undefined) return undefined
    const term = this.choice(name, known.values)
    if (word === undefined) return known.falsy === undefined ? "(not never)" : negate(`(= ${term} ${known.values.indexOf(known.falsy)})`)
    const index = known.values.indexOf(word)
    return index < 0 ? undefined : `(= ${term} ${index})`
  }

  private feature(
    query:
      | { readonly type: "plain"; readonly name: string; readonly value: MediaFeatureValue }
      | { readonly type: "boolean"; readonly name: string }
      | { readonly type: "range"; readonly name: string; readonly operator: MediaFeatureComparison; readonly value: MediaFeatureValue }
      | {
          readonly type: "interval"
          readonly name: string
          readonly start: MediaFeatureValue
          readonly startOperator: MediaFeatureComparison
          readonly end: MediaFeatureValue
          readonly endOperator: MediaFeatureComparison
        },
    box: Box
  ): Truth {
    const name = query.name.toLowerCase()
    const lower = (feature: Omit<Feature, "name">): string | undefined => this.ranged({ name, ...feature }, box) ?? this.named({ name, ...feature }, box)
    const mirrored: Readonly<Record<MediaFeatureComparison, MediaFeatureComparison>> = {
      equal: "equal",
      "greater-than": "less-than",
      "greater-than-equal": "less-than-equal",
      "less-than": "greater-than",
      "less-than-equal": "greater-than-equal",
    }
    const terms =
      query.type === "interval"
        ? [lower({ value: query.start, operator: mirrored[query.startOperator] }), lower({ value: query.end, operator: query.endOperator })]
        : [lower({ ...("value" in query ? { value: query.value } : {}), ...(query.type === "range" ? { operator: query.operator } : {}) })]
    const found = terms.filter((term) => term !== undefined)
    return found.length === terms.length
      ? this.exact(both(found))
      : this.opaque(`${box.prefix}(${name}) ${JSON.stringify(query)}`, `the ${box.container ? "container" : "media"} feature '${name}'`)
  }

  private combine(operator: "and" | "or", items: readonly Truth[]): Truth {
    const [yes, no] = [items.map((item) => item.yes), items.map((item) => item.no)]
    return operator === "and" ? { yes: both(yes), no: either(no) } : { yes: either(yes), no: both(no) }
  }

  private media(condition: MediaCondition): Truth {
    if (condition.type === "feature") return this.feature(condition.value, viewport)
    if (condition.type === "not") {
      const { yes, no } = this.media(condition.value)
      return { yes: no, no: yes }
    }
    if (condition.type === "operation")
      return this.combine(
        condition.operator,
        condition.conditions.map((item) => this.media(item))
      )
    return this.opaque(JSON.stringify(condition.value), "an unknown media condition")
  }

  private query({ mediaType, qualifier, condition }: MediaQuery): Truth {
    const type = mediaType.toLowerCase()
    const index = mediaTypes.indexOf(type)
    const medium = this.choice("media type", mediaTypes)
    const typed = this.exact(type === allTypes ? "(not never)" : index < 0 ? "never" : `(= ${medium} ${index})`)
    const truth = this.combine("and", [typed, ...(condition === undefined || condition === null ? [] : [this.media(condition)])])
    return qualifier === "not" ? { yes: truth.no, no: truth.yes } : truth
  }

  private style(query: StyleQuery, box: Box): Truth {
    if (query.type === "not") {
      const { yes, no } = this.style(query.value, box)
      return { yes: no, no: yes }
    }
    if (query.type === "operation")
      return this.combine(
        query.operator,
        query.conditions.map((item) => this.style(item, box))
      )
    return this.opaque(`${box.prefix}style ${JSON.stringify(query.value)}`, "a container style query")
  }

  private container(condition: ContainerCondition, box: Box): Truth {
    switch (condition.type) {
      case "feature":
        return this.feature(condition.value, box)
      case "not": {
        const { yes, no } = this.container(condition.value, box)
        return { yes: no, no: yes }
      }
      case "operation":
        return this.combine(
          condition.operator,
          condition.conditions.map((item) => this.container(item, box))
        )
      case "style":
        return this.style(condition.value, box)
      default:
        return this.opaque(
          `${box.prefix}${JSON.stringify(condition.value)}`,
          condition.type === "scroll-state" ? "a container scroll-state query" : "an unknown container condition"
        )
    }
  }

  private supports(condition: SupportsCondition): Truth {
    switch (condition.type) {
      case "not": {
        const { yes, no } = this.supports(condition.value)
        return { yes: no, no: yes }
      }
      case "and":
      case "or":
        return this.combine(
          condition.type,
          condition.value.map((item) => this.supports(item))
        )
      case "declaration":
        return this.exact(this.flag(`supports (${propertyName(condition.propertyId)}: ${condition.value.trim()})`))
      case "selector":
        return this.exact(this.flag(`supports selector(${condition.value.trim()})`))
      default:
        return this.opaque(`supports ${condition.value}`, `the @supports condition '${condition.value}'`)
    }
  }

  /** Lower one condition. The features of a container query select the container, so equal feature sets share one. */
  condition(condition: CssCondition): Truth {
    if (condition.kind === "opaque") return this.opaque(condition.text, `the condition '${condition.text}'`)
    if (condition.kind === "supports") return this.supports(condition.condition)
    if (!condition.precise) return this.opaque(condition.text, `a number in '${condition.text}' that the parser can change`)
    if (condition.kind === "media")
      return condition.queries.length === 0
        ? this.exact("(not never)")
        : this.combine(
            "or",
            condition.queries.map((query) => this.query(query))
          )
    if (condition.condition === undefined) return this.exact("(not never)")
    const features = [...containerFeatures(condition.condition)].sort().join(" ")
    return this.container(condition.condition, { container: true, prefix: `container ${condition.name ?? ""}[${features}] ` })
  }

  /** A fact of the program, such as the value of a prop. */
  fact(name: string): string {
    return this.flag(name)
  }

  /** `name` has the string `value`. A complete domain lists all strings that it can have. */
  equals(name: string, value: string, domain?: readonly string[]): string {
    const known = this.#strings.get(name) ?? { values: [...(domain ?? [])], closed: domain !== undefined }
    this.#strings.set(name, known)
    if (!known.values.includes(value)) known.values.push(value)
    const term = this.variable(name, { sort: "enum", values: known.values }, "Int", (own) =>
      known.closed ? `(and (>= ${own} 0) (< ${own} ${known.values.length}))` : `(>= ${own} 0)`
    )
    return `(= ${term} ${known.values.indexOf(value)})`
  }

  /** The viewport size in pixels. */
  viewport(axis: "width" | "height"): string {
    return this.size(axis)
  }

  /** All conditions hold. */
  applies(conditions: readonly CssCondition[]): string {
    return both(conditions.map((item) => this.condition(item).yes))
  }

  /** The complete query for `goals`, with the domain of every variable. */
  script(goals: readonly string[]): string {
    const declarations = [...this.#variables.values()].map(({ name, smt }) => `(declare-const ${quote(name)} ${smt})`)
    return [
      "(set-logic QF_LIRA)",
      "(declare-const never Bool)",
      ...declarations,
      "(assert (not never))",
      ...this.#axioms.map((axiom) => `(assert ${axiom})`),
      // One assertion, so that the runner checks that the domain alone is consistent.
      `(assert ${both(goals)})`,
      "(check-sat)",
      "(get-model)",
      "",
    ].join("\n")
  }

  /** Describe one model with the names and units of CSS. */
  describe(read: (name: string) => number | boolean | undefined): string {
    const parts: string[] = []
    for (const { name, kind } of this.#variables.values()) {
      const value = read(name)
      if (value === undefined || name.endsWith(" is true") || name.endsWith(" is false")) continue
      if (kind.sort === "enum") parts.push(typeof value === "boolean" ? `${name}=${value ? "yes" : "no"}` : `${name}=${kind.values[value] ?? value}`)
      else parts.push(`${name}=${Number(Number(value).toFixed(4))}${kind.sort === "length" ? "px" : kind.sort === "resolution" ? "dppx" : ""}`)
    }
    return parts.join(", ") || "every environment"
  }
}

/** The condition `(name: word)` of a media query. */
export const mediaFeature = (name: MediaFeatureId, word: string): CssCondition => ({
  kind: "media",
  text: `@media (${name}: ${word})`,
  precise: true,
  queries: [{ mediaType: "all", condition: { type: "feature", value: { type: "plain", name, value: { type: "ident", value: word } } } }],
})

const containerFeatures = (condition: ContainerCondition): ReadonlySet<string> => {
  if (condition.type === "feature") return new Set([condition.value.name.toLowerCase()])
  if (condition.type === "not") return containerFeatures(condition.value)
  if (condition.type === "operation") return new Set(condition.conditions.flatMap((item) => [...containerFeatures(item)]))
  return new Set([condition.type])
}
