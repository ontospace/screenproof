import { cssExactNumber } from "./scalar"
import { cssText, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken } from "./syntax"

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

const axisOf = (token: CssToken | undefined): Axis | undefined => {
  if (isIdent(token, "width")) return "width"
  return isIdent(token, "height") ? "height" : undefined
}

const asLength = (tokens: readonly CssToken[]): number | undefined => {
  const [number, unit] = trimCss(tokens)
  if (number?.kind !== "number") return undefined
  const magnitude = cssExactNumber(number.value, 0, 1e9)
  if (magnitude === undefined) return undefined
  const px = unit === undefined ? magnitude === 0 : isIdent(unit, "px") && unit?.gap !== true && trimCss(tokens).length === 2
  return px && Number.isFinite(magnitude) && Math.abs(magnitude) <= 1e9 ? magnitude : undefined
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
  readonly applies: (queries: readonly (readonly CssToken[])[], environment: MediaEnvironment) => Truth
}

export const buildMediaModel = (contexts: readonly { readonly media: readonly (readonly CssToken[])[] }[], cap = 1024, includeReducedMotion = true): MediaModel => {
  const bounds: Record<Axis, Set<number>> = { width: new Set<number>(), height: new Set<number>() }
  const cache = new Map<readonly CssToken[], Test>()
  let schemes = false
  let orientations = false
  let reduced = includeReducedMotion

  const comparison = (axis: Axis, operator: Operator, pixels: number): Test => {
    bounds[axis].add(pixels)
    return (environment) => compareCell(environment[axis], operator, pixels)
  }

  const parseFeature = (body: readonly CssToken[]): Test | undefined => {
    const colon = splitCss(body, (t) => isSymbol(t, ":"))
    if (colon.length === 2 && colon[0]?.length === 1 && colon[0][0]?.kind === "ident") {
      const feature = colon[0][0].value.toLowerCase()
      const raw = colon[1]!
      if (feature === "prefers-reduced-motion" && raw.length === 1) {
        if (!isIdent(raw[0], "reduce") && !isIdent(raw[0], "no-preference")) return undefined
        reduced = true
        return (environment) => isIdent(raw[0], environment.reducedMotion)
      }
      if (feature === "orientation" && raw.length === 1) {
        if (!isIdent(raw[0], "portrait") && !isIdent(raw[0], "landscape")) return undefined
        orientations = true
        return (environment) => (environment.orientation === undefined ? undefined : isIdent(raw[0], environment.orientation))
      }
      if (feature === "prefers-color-scheme" && raw.length === 1) {
        if (!isIdent(raw[0], "dark") && !isIdent(raw[0], "light")) return undefined
        schemes = true
        return (environment) => isIdent(raw[0], environment.colorScheme)
      }
      const match = /^(?:(min|max)-)?(width|height)$/.exec(feature)
      const px = asLength(raw)
      if (match !== null && px !== undefined) return comparison(match[2] as Axis, match[1] === "min" ? ">=" : match[1] === "max" ? "<=" : "=", px)
    }
    if (body.length === 1 && isIdent(body[0], "prefers-reduced-motion")) {
      reduced = true
      return (environment) => environment.reducedMotion === "reduce"
    }
    const ranges = splitCss(body, (t) => isSymbol(t, "<") || isSymbol(t, ">") || isSymbol(t, "=")).filter((part) => part.length > 0)
    const operators: Operator[] = []
    for (let i = 0; i < body.length; i += 1) {
      const token = body[i]!
      if (isSymbol(token, "=")) operators.push("=")
      else if (isSymbol(token, "<") || isSymbol(token, ">")) {
        const inclusive = isSymbol(body[i + 1], "=")
        operators.push((token.value + (inclusive ? "=" : "")) as Operator)
        if (inclusive) i += 1
      }
    }
    if (
      operators.length < 1 ||
      operators.length > 2 ||
      ranges.length !== operators.length + 1 ||
      body[0] === undefined ||
      body.at(-1) === undefined ||
      [body[0]!.value, body.at(-1)!.value].some((value) => ["<", ">", "="].includes(value))
    )
      return undefined
    const terms: Test[] = []
    for (let i = 0; i < operators.length; i += 1) {
      const lhs = ranges[i]!
      const rhs = ranges[i + 1]!
      const lhsAxis = lhs.length === 1 ? axisOf(lhs[0]) : undefined
      const rhsAxis = rhs.length === 1 ? axisOf(rhs[0]) : undefined
      if ((lhsAxis === undefined) === (rhsAxis === undefined)) return undefined
      const pixels = asLength(lhsAxis === undefined ? lhs : rhs)
      if (pixels === undefined) return undefined
      if (operators.length === 2 && (operators[0]![0] !== operators[1]![0] || operators[0] === "=")) return undefined
      terms.push(comparison((lhsAxis ?? rhsAxis)!, lhsAxis === undefined ? invertOperator(operators[i]!) : operators[i]!, pixels))
    }
    return (environment) => andTruth(terms.map((term) => term(environment)))
  }

  const parse = (raw: readonly CssToken[], depth = 0): Test => {
    const tokens = trimCss(raw)
    if (depth > 16) return () => undefined
    const lists = splitCss(tokens, (t) => isSymbol(t, ","))
    if (lists.length > 1) {
      const terms = lists.map((term) => parse(term, depth + 1))
      return (environment) => orTruth(terms.map((term) => term(environment)))
    }
    const first = tokens[0]
    const afterFirst = trimCss(tokens.slice(1))
    if (isIdent(first, "not") && afterFirst[0]?.kind === "ident") {
      const term = parse(afterFirst, depth + 1)
      return (environment) => negateTruth(term(environment))
    }
    for (const op of ["or", "and"] as const) {
      const parts = splitCss(tokens, (t) => isIdent(t, op))
      if (parts.length <= 1) continue
      const terms = parts.map((part) => parse(part, depth + 1))
      return (environment) => (op === "and" ? andTruth : orTruth)(terms.map((term) => term(environment)))
    }
    if (isIdent(first, "not") || isIdent(first, "only")) {
      const term = parse(afterFirst, depth + 1)
      return isIdent(first, "not") ? (environment) => negateTruth(term(environment)) : term
    }
    if (tokens.length === 1 && first?.kind === "ident") {
      if (isIdent(first, "all") || isIdent(first, "screen")) return () => true
      if (isIdent(first, "print") || isIdent(first, "speech")) return () => false
    }
    if (isSymbol(first, "(") && matchingEnd(tokens, 0) === tokens.length - 1) {
      const body = trimCss(tokens.slice(1, -1))
      const feature = parseFeature(body)
      if (feature !== undefined) return feature
      if (isSymbol(body[0], "(") || isIdent(body[0], "not")) return parse(body, depth + 1)
    }
    return () => undefined
  }

  for (const context of contexts) for (const query of context.media) if (!cache.has(query)) cache.set(query, parse(query))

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

export const describeConditions = (context: { readonly media: readonly (readonly CssToken[])[]; readonly opaque: readonly string[] }): string =>
  [...context.opaque, ...context.media.map(cssText)].join(" and ") || "the stylesheet rule"
