import type { RouteEntry, RouteOwner, RouteSegment } from "./types"

export const ownerKey = (owner?: RouteOwner): string => JSON.stringify(owner ? [owner.kind, owner.root, owner.slot] : [])

export const byOwner = <T extends { readonly owner?: RouteOwner }>(routes: readonly T[]): T[][] => [...Map.groupBy(routes, (route) => ownerKey(route.owner)).values()]

/** A pattern is not a URL. A question mark after a parameter belongs to its grammar. */
export const parsePattern = (pattern: string, sensitive = true): RouteSegment[] =>
  pattern
    .split("/")
    .filter(Boolean)
    .map((part): RouteSegment => {
      if (part.startsWith("*")) return { kind: "wildcard", required: part === "*+" }
      const optional = part.endsWith("?")
      const value = optional ? part.slice(0, -1) : part
      return value.startsWith(":") ? { kind: "param", name: value.slice(1), optional } : { kind: "static", value, optional, sensitive }
    })

export const segmentsOf = (entry: RouteEntry): readonly RouteSegment[] => entry.segments ?? parsePattern(entry.pattern, entry.owner?.kind !== "react-router")

export interface Branch {
  readonly route: RouteEntry
  readonly segments: readonly RouteSegment[]
  readonly order: number
}

export const branches = (routes: readonly RouteEntry[]): Branch[] => routes.map((route, order) => ({ route, segments: segmentsOf(route), order }))

export interface Match {
  readonly branch: Branch
  readonly score: number
}

const specificity = (part: RouteSegment | undefined): number => {
  if (part === undefined) return 4
  if (part.kind === "static") return 3
  if (part.kind === "param") return 2
  return 1
}

/** Negative means a wins. Only declaration order breaks a tie. */
export const priority = (a: Match, b: Match): number => {
  const kind = a.branch.route.owner?.kind
  if (kind === "react-router") return b.score - a.score
  if (kind !== "nextjs" && kind !== "expo-router") return 0
  const left = a.branch.segments
  const right = b.branch.segments
  for (let i = 0; i < Math.max(left.length, right.length); ++i) {
    const l = left[i]
    const r = right[i]
    // Next rejects an optional catch-all at an existing index. It also
    // rejects sibling required and optional catch-alls at the same prefix.
    if (kind === "nextjs" && ((l === undefined && r?.kind === "wildcard" && !r.required) || (r === undefined && l?.kind === "wildcard" && !l.required))) return 0
    const diff = specificity(r) - specificity(l)
    if (diff !== 0) return diff
  }
  return 0
}

interface Cursor extends Match {
  readonly at: number
}

interface State {
  readonly cursors: readonly Cursor[]
  readonly matches: readonly Match[]
}

const key = (cursor: Cursor): string => `${cursor.branch.order}:${cursor.at}`
const signature = (state: State): string => state.cursors.map((cursor) => `${key(cursor)}:${cursor.score}`).join(",")

// Epsilon closure. For a fixed branch and position, all continuations are
// identical. Retain its best score when several optional expansions converge.
const close = (pending: Cursor[]): State => {
  const positions = new Map<string, Cursor>()
  for (const cursor of pending) {
    const id = key(cursor)
    if ((positions.get(id)?.score ?? -Infinity) >= cursor.score) continue
    positions.set(id, cursor)
    const segment = cursor.branch.segments[cursor.at]
    if (segment !== undefined && (segment.kind === "wildcard" ? !segment.required : segment.optional)) {
      pending.push({ ...cursor, at: cursor.at + 1 })
    }
  }
  const cursors = [...positions.values()].sort((a, b) => a.branch.order - b.branch.order || a.at - b.at)
  const matches = cursors.filter((c) => c.at === c.branch.segments.length).sort(priority)
  return { cursors, matches }
}

const start = (all: readonly Branch[]): State =>
  close(
    all.map((branch) => {
      // React Router counts segments, adds 10 per literal, 3 per parameter,
      // and 2 for an index. The single splat contributes one segment minus 2.
      const score = (branch.route.index ? 2 : 0) - (branch.segments.some((s) => s.kind === "wildcard") ? 1 : 0)
      return { branch, score, at: 0 }
    })
  )

// React Router uses the ECMAScript RegExp i flag without u. Canonicalization
// works on UTF-16 units and cannot turn a non-ASCII character into ASCII.
const canonical = (unit: string): string => {
  const upper = unit.toUpperCase()
  return upper.length !== 1 || (unit.charCodeAt(0) >= 128 && upper.charCodeAt(0) < 128) ? unit : upper
}
const fold = (value: string): string => value.split("").map(canonical).join("")
export const accepts = (segment: RouteSegment, value: string): boolean =>
  segment.kind !== "static" || (segment.sensitive ? segment.value === value : fold(segment.value) === fold(value))

const advance = (state: State, value: string): State => {
  const pending: Cursor[] = []
  for (const cursor of state.cursors) {
    const { branch, at, score } = cursor
    const segment = branch.segments[at]
    if (segment === undefined || !accepts(segment, value)) continue
    if (segment.kind === "wildcard") {
      // Consume one or more. Only the optional splat also has an epsilon edge.
      pending.push(cursor, { branch, at: at + 1, score })
    } else {
      pending.push({ branch, at: at + 1, score: score + (segment.kind === "static" ? 11 : 4) })
    }
  }
  return close(pending)
}

export const concreteMatches = (all: readonly Branch[], parts: readonly string[]): readonly Match[] => parts.reduce(advance, start(all)).matches

// A case-insensitive class may contain more than upper and lower spellings
// (e.g. Greek sigma). The inverse is needed only for mixed case policies.
let inverse: Map<string, string[]> | undefined
const spellings = (unit: string): readonly string[] => {
  if (!inverse) {
    inverse = new Map()
    for (let i = 0; i <= 0xffff; i++) {
      const char = String.fromCharCode(i)
      const key = canonical(char)
      if (key !== char) inverse.set(key, [...(inverse.get(key) ?? [key]), char])
    }
  }
  return inverse.get(unit) ?? [unit]
}

const otherSpelling = (literal: string, exact: ReadonlySet<string>): string | undefined => {
  if (!exact.has(literal)) return literal
  const variants = fold(literal).split("").map(spellings)
  const offsets = variants.map(() => 0)
  // Each rejected combination exhausts one distinct exact literal.
  for (;;) {
    const candidate = variants.map((chars, i) => chars[offsets[i]!]!).join("")
    if (!exact.has(candidate)) return candidate
    let index = 0
    while (index < offsets.length && offsets[index]! + 1 === variants[index]!.length) offsets[index++] = 0
    if (index === offsets.length) return undefined
    offsets[index] = offsets[index]! + 1
  }
}

// The outgoing guards partition the infinite segment alphabet into exact
// literals, their case-insensitive classes and a single residual class.
const alphabet = (state: State): Set<string> => {
  const exact = new Set<string>()
  const folded = new Map<string, string>()
  let any = false
  for (const { branch, at } of state.cursors) {
    const segment = branch.segments[at]
    if (segment === undefined) continue
    if (segment.kind !== "static") any = true
    else if (segment.sensitive) exact.add(segment.value)
    else folded.set(fold(segment.value), segment.value)
  }
  for (const value of folded.values()) {
    const other = otherSpelling(value, exact)
    if (other !== undefined) exact.add(other)
  }
  if (any) {
    let fresh = "x"
    while (exact.has(fresh) || folded.has(fold(fresh))) fresh += "x"
    exact.add(fresh)
  }
  return exact
}

export interface RequestClass {
  readonly witness: string
  readonly matches: readonly Match[]
}

/** Reachable subset construction over the union of all branches at one entry
 * point. Every word reaching a state has the same ordered set of matches.
 * Splat loops terminate by state equality, with no bound on URL length. */
export const requestClasses = (all: readonly Branch[]): { classes: RequestClass[]; stateCount: number } => {
  const initial = start(all)
  const queue = [{ state: initial, path: "" }]
  const seen = new Set([signature(initial)])
  const classes: RequestClass[] = []
  for (const { state, path } of queue) {
    if (state.matches.length > 0) classes.push({ witness: path || "/", matches: state.matches })
    for (const value of alphabet(state)) {
      const next = advance(state, value)
      const id = signature(next)
      if (seen.has(id)) continue
      seen.add(id)
      queue.push({ state: next, path: `${path}/${encodeURIComponent(value)}` })
    }
  }
  return { classes, stateCount: seen.size }
}
