import type { MediaCondition as TypedCondition, MediaFeatureComparison, MediaFeatureValue, MediaQuery, QueryFeatureFor_MediaFeatureId } from "lightningcss"
import { shortestSingle, singlePrecisionSafe } from "../../lang/css/exact"
import { isIdent, isSymbol, type CssToken, type Declaration, type MediaCondition } from "./syntax"

export type Truth = true | false | undefined
export const andTruth = (items: readonly Truth[]): Truth => (items.includes(false) ? false : items.includes(undefined) ? undefined : true)
export const orTruth = (items: readonly Truth[]): Truth => (items.includes(true) ? true : items.includes(undefined) ? undefined : false)
export const negateTruth = (value: Truth): Truth => (value === undefined ? undefined : !value)

type Axis = "width" | "height"
type Mode = "reduce" | "no-preference"
type Scheme = "dark" | "light"
type Orientation = "portrait" | "landscape"
type Operator = "<" | "<=" | "=" | ">=" | ">"
interface AxisCell {
  readonly lo: number
  readonly hi: number
}

export interface MediaEnvironment {
  readonly width: AxisCell
  readonly height: AxisCell
  readonly reducedMotion: Mode
  readonly colorScheme: Scheme
  readonly orientation?: Orientation
}

type Test = (environment: MediaEnvironment) => Truth

const invertOperator = (operator: Operator): Operator => {
  if (operator === "<") return ">"
  if (operator === "<=") return ">="
  if (operator === ">") return "<"
  return operator === ">=" ? "<=" : "="
}

const compareCell = ({ lo, hi }: AxisCell, operator: Operator, value: number): boolean => {
  // Cells are points or open intervals split at every comparison constant.
  if (operator === "=") return lo === hi && lo === value
  if (operator === "<") return hi < value || (hi === value && lo < hi)
  if (operator === "<=") return hi <= value
  if (operator === ">") return lo > value || (lo === value && lo < hi)
  return lo >= value
}

/** Media queries use the initial font size, which is 16px unless the user changes the browser setting. */
const mediaUnits: Readonly<Record<string, number>> = { px: 1, em: 16, rem: 16 }

const asLength = (value: MediaFeatureValue, precise: boolean): number | undefined => {
  if (!precise) return undefined
  const length = value.type === "length" ? value.value : undefined
  const scale = length?.type === "value" ? mediaUnits[length.value.unit] : 1
  const amount = length?.type === "value" ? length.value.value : (value.type === "number" || value.type === "integer") && value.value === 0 ? 0 : undefined
  if (scale === undefined || amount === undefined || !Number.isFinite(amount) || Math.abs(amount) > 1e6) return undefined
  return shortestSingle(amount) * scale
}

const comparisons: Readonly<Record<MediaFeatureComparison, Operator>> = {
  equal: "=",
  "greater-than": ">",
  "greater-than-equal": ">=",
  "less-than": "<",
  "less-than-equal": "<=",
}

const partitions = (bounds: ReadonlySet<number>): AxisCell[] => {
  const sorted = [...bounds].filter((x) => x >= 0).sort((a, b) => a - b)
  const first = sorted[0]
  if (first === undefined)
    return [
      { lo: 0, hi: 0 },
      { lo: 0, hi: Infinity },
    ]
  const cells: AxisCell[] = []
  let prev = 0
  for (const boundary of sorted) {
    if (prev < boundary) cells.push({ lo: prev, hi: boundary })
    if (boundary > 0) cells.push({ lo: boundary, hi: boundary })
    prev = boundary
  }
  cells.push({ lo: prev, hi: Infinity })
  return cells
}

export interface MediaModel {
  readonly environments: readonly MediaEnvironment[]
  readonly exceeded: boolean
  readonly applies: (queries: readonly MediaCondition[], environment: MediaEnvironment) => Truth
}

export const isSchemeCall = (tokens: readonly CssToken[], index: number): boolean =>
  isIdent(tokens[index], "light-dark") && tokens[index + 1]?.gap !== true && isSymbol(tokens[index + 1], "(")

interface MediaContext {
  readonly media: readonly MediaCondition[]
  readonly declarations?: readonly Declaration[]
  readonly frames?: readonly { readonly declarations: readonly Declaration[] }[]
}

/** light-dark() depends on the preferred scheme without a media query. */
const choosesScheme = ({ declarations = [], frames = [] }: MediaContext): boolean =>
  [declarations, ...frames.map((frame) => frame.declarations)].some((items) => items.some(({ value }) => value.some((_, index) => isSchemeCall(value, index))))

export const buildMediaModel = (contexts: readonly MediaContext[], cap = 1024, includeReducedMotion = true): MediaModel => {
  const bounds: Record<Axis, Set<number>> = { width: new Set<number>(), height: new Set<number>() }
  const cache = new Map<MediaCondition, Test>()
  let schemes = contexts.some(choosesScheme)
  let orientations = false
  let reduced = includeReducedMotion

  const comparison = (axis: Axis, operator: Operator, pixels: number): Test => {
    bounds[axis].add(pixels)
    return (environment) => compareCell(environment[axis], operator, pixels)
  }

  const unresolved: Test = () => undefined

  const feature = (query: QueryFeatureFor_MediaFeatureId, precise: boolean): Test => {
    const { name } = query
    if (name === "width" || name === "height") {
      if (query.type === "plain" || query.type === "range") {
        const pixels = asLength(query.value, precise)
        return pixels === undefined ? unresolved : comparison(name, query.type === "plain" ? "=" : comparisons[query.operator], pixels)
      }
      if (query.type !== "interval") return unresolved
      const [start, end] = [asLength(query.start, precise), asLength(query.end, precise)]
      if (start === undefined || end === undefined) return unresolved
      const terms = [comparison(name, invertOperator(comparisons[query.startOperator]), start), comparison(name, comparisons[query.endOperator], end)]
      return (environment) => andTruth(terms.map((term) => term(environment)))
    }
    if (name === "prefers-reduced-motion" && query.type === "boolean") {
      reduced = true
      return (environment) => environment.reducedMotion === "reduce"
    }
    const word = query.type === "plain" && query.value.type === "ident" ? query.value.value.toLowerCase() : undefined
    if (name === "prefers-reduced-motion" && (word === "reduce" || word === "no-preference")) {
      reduced = true
      return (environment) => environment.reducedMotion === word
    }
    if (name === "orientation" && (word === "portrait" || word === "landscape")) {
      orientations = true
      return (environment) => (environment.orientation === undefined ? undefined : environment.orientation === word)
    }
    if (name === "prefers-color-scheme" && (word === "dark" || word === "light")) {
      schemes = true
      return (environment) => environment.colorScheme === word
    }
    return unresolved
  }

  const condition = (query: TypedCondition, precise: boolean): Test => {
    if (query.type === "feature") return feature(query.value, precise)
    if (query.type === "not") {
      const term = condition(query.value, precise)
      return (environment) => negateTruth(term(environment))
    }
    if (query.type !== "operation") return unresolved
    const terms = query.conditions.map((item) => condition(item, precise))
    const combine = query.operator === "and" ? andTruth : orTruth
    return (environment) => combine(terms.map((term) => term(environment)))
  }

  const mediaQuery = (query: MediaQuery, precise: boolean): Test => {
    const type = query.mediaType.toLowerCase()
    const active = type === "all" || type === "screen" ? true : type === "print" || type === "speech" ? false : undefined
    const term = query.condition === undefined || query.condition === null ? undefined : condition(query.condition, precise)
    return (environment) => {
      const value = andTruth([active, ...(term === undefined ? [] : [term(environment)])])
      return query.qualifier === "not" ? negateTruth(value) : value
    }
  }

  const compile = ({ text, queries, valid, precise: kept }: MediaCondition): Test => {
    if (!valid) return unresolved
    if (queries.length === 0) return () => true
    const precise = kept !== false && singlePrecisionSafe(text)
    const terms = queries.map((query) => mediaQuery(query, precise))
    return (environment) => orTruth(terms.map((term) => term(environment)))
  }

  for (const context of contexts) for (const query of context.media) if (!cache.has(query)) cache.set(query, compile(query))

  const widths = bounds.width.size === 0 ? [{ lo: 0, hi: Infinity }] : partitions(bounds.width)
  const heights = bounds.height.size === 0 ? [{ lo: 0, hi: Infinity }] : partitions(bounds.height)
  const schemeValues: Scheme[] = schemes ? ["light", "dark"] : ["light"]
  const reducedValues: Mode[] = reduced ? ["no-preference", "reduce"] : ["no-preference"]
  const orientationValues: readonly (Orientation | undefined)[] = orientations ? ["portrait", "landscape"] : [undefined]
  const exceeded = widths.length * heights.length * schemeValues.length * reducedValues.length * orientationValues.length > cap
  const environments: MediaEnvironment[] = []
  if (!exceeded) {
    for (const width of widths)
      for (const height of heights)
        for (const colorScheme of schemeValues)
          for (const reducedMotion of reducedValues)
            for (const orientation of orientationValues) {
              if (orientation === "landscape" && width.hi <= height.lo) continue
              if (orientation === "portrait" && !(width.lo < height.hi || (width.lo === width.hi && height.lo === height.hi && width.lo === height.hi))) continue
              environments.push({ width, height, colorScheme, reducedMotion, ...(orientation === undefined ? {} : { orientation }) })
            }
  }
  return {
    environments,
    exceeded,
    applies: (queries, environment) => andTruth(queries.map((query) => cache.get(query)?.(environment))),
  }
}

export const describeMedia = (env: MediaEnvironment): string => {
  const axis = (name: string, { lo, hi }: AxisCell) => (hi === Infinity && lo === 0 ? [] : [lo === hi ? `${name}=${lo}px` : `${lo}px<${name}<${hi === Infinity ? "∞" : `${hi}px`}`])
  return [
    ...axis("width", env.width),
    ...axis("height", env.height),
    ...(env.orientation === undefined ? [] : [`orientation=${env.orientation}`]),
    `motion=${env.reducedMotion}`,
    `scheme=${env.colorScheme}`,
  ].join(", ")
}

export const describeConditions = (context: { readonly media: readonly MediaCondition[]; readonly opaque: readonly { readonly text: string }[] }): string =>
  [...context.opaque, ...context.media].map(({ text }) => text).join(" and ") || "the stylesheet rule"
