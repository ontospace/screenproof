// Lower transitions, keyframes and layer hints of a stylesheet into compositor targets.
import { compareLayer, cssWide, type Reading } from "../../../extract/css/cascade"
import { parseStylesheets, type Declaration, type StyleRule, type Stylesheets } from "../../../extract/css/syntax"
import { readTransitions, transitionDefaults, type Transition } from "../../../extract/css/transitions"
import { typedValue } from "../../../lang/css/declaration"
import { typedNumbers } from "../../../lang/css/math"
import { baseProperty, propertyKeywords } from "../../../lang/css/shorthand"
import { componentValues, cssText, isIdent, isSymbol, matchingEnd, topLevelIndex, trimCss, type CssToken } from "../../../lang/css/tokens"
import { classifyCompositorProperty, isDiscreteProperty } from "./compositor-animation-model"

export interface AnimationTarget {
  readonly property: string
  readonly line: number
  readonly origin: string
}

export interface LayerTarget {
  readonly property: string
  readonly line: number
  readonly origin: string
  readonly maxLayers: number
  readonly universal?: boolean
}

export interface CssModel {
  readonly animations: readonly AnimationTarget[]
  readonly layers: readonly LayerTarget[]
  readonly incomplete: readonly string[]
  /** Properties of positive-duration animations that change at one instant. */
  readonly discrete: readonly AnimationTarget[]
}

const transforms3d = new Set(["translateZ", "translate3d", "rotate3d", "matrix3d"])
const promotedProperties = new Set(["transform", "translate", "rotate", "scale", "opacity", "filter", "backdrop-filter"])

const hasDepth = (property: "translate" | "rotate" | "scale", text: string): boolean => {
  if (property === "rotate") {
    // The published type nests the axis under `xyz`, but the parser returns its components directly.
    const axis = typedValue(property, text) as { readonly x?: unknown; readonly y?: unknown } | undefined
    return [axis?.x, axis?.y].some((component) => typeof component === "number" && component !== 0)
  }
  const value = property === "translate" ? typedValue("translate", text) : typedValue("scale", text)
  return typeof value === "object" && typedNumbers(value.z).some((number) => number.value !== (property === "scale" ? 1 : 0))
}

/** A value that gives the element its own compositor layer. The name can use the CSS or the DOM style spelling. */
export const isLayerHint = (key: string, value: string): boolean => {
  const property = key === "willChange" ? "will-change" : baseProperty(key.toLowerCase())
  if (property === "will-change") return [...(propertyKeywords(property, componentValues(value) ?? []) ?? [])].some((name) => promotedProperties.has(baseProperty(name)))
  if (property === "transform") return typedValue("transform", value)?.some((item) => transforms3d.has(item.type)) === true
  return (property === "translate" || property === "rotate" || property === "scale") && hasDepth(property, value)
}

/** One selector under one set of conditions. Declarations of other rules can also apply to the same element. */
interface Scope {
  readonly origin: string
  readonly entries: { readonly rule: StyleRule; readonly declaration: Declaration }[]
}

const scopes = (rules: readonly StyleRule[]): readonly Scope[] => {
  const found = new Map<string, Scope>()
  for (const rule of rules) {
    // The after-change style supplies the transition, and a @starting-style rule is not part of it.
    if (rule.opaque.some(({ text }) => text === "@starting-style")) continue
    const conditions = [...rule.media, ...rule.opaque].map(({ text }) => text)
    for (const { text } of rule.selector) {
      const key = JSON.stringify([text, conditions])
      const scope = found.get(key) ?? { origin: text, entries: [] }
      found.set(key, scope)
      for (const declaration of rule.declarations) scope.entries.push({ rule, declaration })
    }
  }
  for (const { entries } of found.values())
    entries.sort(
      (a, b) =>
        Number(b.declaration.important) - Number(a.declaration.important) || compareLayer(b.rule, a.rule, a.declaration.important) || b.declaration.order - a.declaration.order
    )
  return [...found.values()]
}

const maxValues = 64
type Expansion = { readonly values: readonly (readonly CssToken[])[] } | { readonly reason: string }

/** Every token list that the declared custom properties can supply. The element decides which one applies. */
const expansions = (tokens: readonly CssToken[], variables: ReadonlyMap<string, readonly (readonly CssToken[])[]>, seen: ReadonlySet<string> = new Set()): Expansion => {
  const at = tokens.findIndex((token, index) => isIdent(token, "var") && isSymbol(tokens[index + 1], "("))
  if (at < 0) return { values: [tokens] }
  const end = matchingEnd(tokens, at + 1)
  const body = trimCss(tokens.slice(at + 2, end))
  const name = body[0]?.value ?? ""
  const comma = topLevelIndex(body, 0, (token) => isSymbol(token, ","))
  const declared = variables.get(name) ?? []
  if (seen.has(name)) return { reason: `a cycle through '${name}'` }
  if (declared.length === 0 && comma < 0) return { reason: `the value of '${name}', which the stylesheet does not declare` }
  const space: CssToken = { kind: "space", text: " ", value: " ", line: tokens[at]!.line }
  const values: (readonly CssToken[])[] = []
  const rest = expansions(tokens.slice(end + 1), variables, seen)
  if ("reason" in rest) return rest
  for (const option of [...declared, ...(comma < 0 ? [] : [trimCss(body.slice(comma + 1))])]) {
    const inner = expansions(option, variables, new Set([...seen, name]))
    if ("reason" in inner) return inner
    for (const middle of inner.values) for (const tail of rest.values) values.push(trimCss([...tokens.slice(0, at), space, ...middle, space, ...tail]))
    if (values.length > maxValues) return { reason: `more than ${maxValues} custom property values` }
  }
  return { values }
}

const customProperties = ({ rules }: Stylesheets): ReadonlyMap<string, readonly (readonly CssToken[])[]> => {
  const values = new Map<string, (readonly CssToken[])[]>()
  for (const { property, value } of rules.flatMap((rule) => rule.declarations)) if (property.startsWith("--")) values.set(property, [...(values.get(property) ?? []), value])
  return values
}

interface Slot<T> {
  readonly lists: readonly (readonly T[])[]
  readonly line?: number
}

export const lowerCss = (css: string, maxItems: number): CssModel => {
  const sheet = parseStylesheets([{ filePath: "input.css", source: css }])
  const variables = customProperties(sheet)
  const animations: AnimationTarget[] = []
  const discrete: AnimationTarget[] = []
  const layers: LayerTarget[] = []
  const incomplete = new Set(sheet.issues.map(({ line, message }) => `Stylesheet line ${line}: ${message}`))

  const animate = (target: AnimationTarget): void => {
    if (target.property === "all" || classifyCompositorProperty(target.property) !== "unknown") animations.push(target)
    else if (isDiscreteProperty(target.property)) discrete.push(target)
    else incomplete.add(`The transition or animation of '${target.property}' at line ${target.line} has no rendering cost in the property model.`)
  }

  /** Read one component of the winning transition declaration, for every possible custom property value. */
  const slot = <K extends "property" | "duration">({ entries }: Scope, key: K): Slot<Transition[K]> => {
    for (const { declaration } of entries) {
      const property = baseProperty(declaration.property)
      if (property !== "transition" && property !== `transition-${key}`) continue
      const { line } = declaration
      const expanded = expansions(declaration.value, variables)
      if ("reason" in expanded) {
        incomplete.add(`Dynamic transition at line ${line} depends on ${expanded.reason}.`)
        return { lists: [], line }
      }
      const readings = expanded.values.map((tokens): Reading<readonly Transition[K][]> => readTransitions(key, tokens, { ...declaration, property }))
      if (readings.every((reading) => reading.kind === "invalid") && expanded.values.length === 1 && expanded.values[0] === declaration.value) continue
      const lists: (readonly Transition[K][])[] = []
      for (const reading of readings) {
        if (reading.kind === "unknown") incomplete.add(`Dynamic transition at line ${line}: ${reading.reason}`)
        else lists.push(reading.kind === "value" ? reading.value : [transitionDefaults[key]])
      }
      return { lists, line }
    }
    return { lists: [[transitionDefaults[key]]] }
  }

  for (const scope of scopes(sheet.rules)) {
    const { origin, entries } = scope
    const properties = slot(scope, "property")
    const durations = slot(scope, "duration")
    const running = new Set(
      properties.lists.flatMap((names) => durations.lists.flatMap((times) => names.filter((name, index) => name !== "none" && times[index % times.length]! > 0)))
    )
    for (const property of running) animate({ property, line: properties.line ?? durations.line ?? 1, origin: `CSS transition on ${origin}` })

    const winner = (name: string): Declaration | undefined => entries.find(({ declaration }) => baseProperty(declaration.property) === name)?.declaration
    for (const name of ["will-change", "transform", "translate", "rotate", "scale"]) {
      const declaration = winner(name)
      if (declaration === undefined || cssWide(declaration.value) !== undefined) continue
      const expanded = expansions(declaration.value, variables)
      if ("reason" in expanded) {
        incomplete.add(`The layer hint '${name}' at line ${declaration.line} depends on ${expanded.reason}.`)
        continue
      }
      if (!expanded.values.some((tokens) => isLayerHint(name, cssText(tokens)))) continue
      const singleton = ["html", ":root", "body"].includes(origin)
      layers.push({ line: declaration.line, property: name, origin, maxLayers: singleton ? 1 : maxItems, universal: origin === "*" })
      break
    }
  }

  const keyframes = new Map(sheet.keyframes.map((rule) => [JSON.stringify([rule.name, ...[...rule.media, ...rule.opaque].map(({ text }) => text)]), rule]))
  for (const { name, frames, line, opaque } of keyframes.values()) {
    if (frames.length === 0 && opaque.length > 0) incomplete.add(`The animation at line ${line} depends on ${opaque.at(-1)!.text}.`)
    const byProperty = new Map<string, Declaration[]>()
    for (const declaration of frames.flatMap((frame) => frame.declarations)) {
      const property = baseProperty(declaration.property)
      if (declaration.important || property.startsWith("animation-")) continue
      byProperty.set(property, [...(byProperty.get(property) ?? []), declaration])
    }
    for (const [property, values] of byProperty)
      if (values.length === 1 || new Set(values.map(({ value }) => cssText(value))).size > 1) animate({ property, line: values[0]!.line, origin: `@keyframes ${name}` })
  }
  return { animations, layers, discrete, incomplete: [...incomplete] }
}
