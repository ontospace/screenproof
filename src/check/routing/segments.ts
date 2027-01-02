import type { RouteEntry, RouteSegment } from "./types"

export type ParsedSegment = RouteSegment | { readonly kind: "group"; readonly value: string }

/** Classify one segment in the public notation: `:name`, `*`, `*+` (one or more), `(group)` or literal text. A final `?` makes a name or text optional. */
const patternSegment = (text: string): ParsedSegment => {
  if (text.startsWith("*")) return { kind: "wildcard", required: text === "*+" }
  if (text.startsWith("(") && text.endsWith(")")) return { kind: "group", value: text }
  const optional = text.endsWith("?")
  const value = optional ? text.slice(0, -1) : text
  if (value.startsWith(":")) return { kind: "param", name: value.slice(1), optional }
  return { kind: "static", value, optional, sensitive: false }
}

/** Segments of a pattern string, with route groups. A query or fragment is not part of the path. */
export const splitPattern = (pattern: string): readonly ParsedSegment[] =>
  pattern
    .replace(/(?:#|\?(?=[^/])).*$/s, "")
    .split("/")
    .filter((part) => part !== "")
    .map(patternSegment)

/** Segments of a public pattern. A parenthesized segment is literal text here, because only `qualifiedPattern` has groups. */
export const publicSegments = (pattern: string): readonly RouteSegment[] =>
  splitPattern(pattern).map((segment): RouteSegment => (segment.kind === "group" ? { kind: "static", value: segment.value, optional: false, sensitive: false } : segment))

export const routeSegments = (route: RouteEntry): readonly RouteSegment[] => route.segments ?? publicSegments(route.pattern)

/** Every concrete segment list of a pattern. Each optional segment is first present, then absent. */
export const optionalVariants = (segments: readonly ParsedSegment[]): readonly (readonly ParsedSegment[])[] =>
  segments.reduceRight<readonly (readonly ParsedSegment[])[]>(
    (tails, segment) => {
      const present = tails.map((tail) => [segment, ...tail])
      return "optional" in segment && segment.optional === true ? [...present, ...tails] : present
    },
    [[]]
  )
