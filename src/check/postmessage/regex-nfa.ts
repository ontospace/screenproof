// Thompson NFA builder over the regexpp AST for the pure-TS origin DFA refuter.
import { RegExpParser, type AST } from "@eslint-community/regexpp"

/** A character range [lo, hi] inclusive in UTF-16 code units. */
export interface CharRange {
  readonly lo: number
  readonly hi: number
}

export interface NfaEdge {
  readonly to: number
  readonly range: CharRange | null
}

export interface Nfa {
  readonly start: number
  readonly accept: number
  readonly edges: NfaEdge[][]
}

export interface NfaBuilder {
  readonly edges: NfaEdge[][]
  readonly newState: () => number
}

export const MIN_CODE = 32
export const MAX_CODE = 126

export const makeNfaBuilder = (): NfaBuilder => {
  const edges: NfaEdge[][] = []
  const newState = (): number => {
    const id = edges.length
    edges.push([])
    return id
  }
  return { edges, newState }
}

export const addEdge = (edges: NfaEdge[][], from: number, to: number, range: CharRange | null): void => {
  const list = edges[from]
  if (list !== undefined) list.push({ to, range })
}

export const cloneFrag = (ctx: NfaBuilder, src: Nfa): { start: number; accept: number } => {
  const start = ctx.newState()
  const accept = ctx.newState()
  addEdge(ctx.edges, start, src.start, null)
  addEdge(ctx.edges, src.accept, accept, null)
  return { start, accept }
}

const rangeAny = (): CharRange => ({ lo: MIN_CODE, hi: MAX_CODE })

const invertRanges = (ranges: readonly CharRange[]): CharRange[] => {
  const sorted = [...ranges].sort((a, b) => a.lo - b.lo || a.hi - b.hi)
  const out: CharRange[] = []
  let cur = MIN_CODE
  for (const r of sorted) {
    const lo = Math.max(r.lo, MIN_CODE)
    const hi = Math.min(r.hi, MAX_CODE)
    if (lo > hi) continue
    if (lo > cur) out.push({ lo: cur, hi: lo - 1 })
    cur = Math.max(cur, hi + 1)
  }
  if (cur <= MAX_CODE) out.push({ lo: cur, hi: MAX_CODE })
  return out
}

export const literalFrag = (ctx: NfaBuilder, text: string): Nfa => {
  const start = ctx.newState()
  let cur = start
  for (let i = 0; i < text.length; i += 1) {
    const code = text.charCodeAt(i)
    const next = ctx.newState()
    addEdge(ctx.edges, cur, next, { lo: code, hi: code })
    cur = next
  }
  return { start, accept: cur, edges: ctx.edges }
}

const rangesFrag = (ctx: NfaBuilder, ranges: readonly CharRange[]): Nfa => {
  const start = ctx.newState()
  const accept = ctx.newState()
  for (const r of ranges) addEdge(ctx.edges, start, accept, r)
  return { start, accept, edges: ctx.edges }
}

export const sigmaStarFrag = (ctx: NfaBuilder): Nfa => {
  const s = ctx.newState()
  addEdge(ctx.edges, s, s, rangeAny())
  return { start: s, accept: s, edges: ctx.edges }
}

export const concatFrag = (ctx: NfaBuilder, a: Nfa, b: Nfa): Nfa => {
  addEdge(ctx.edges, a.accept, b.start, null)
  return { start: a.start, accept: b.accept, edges: ctx.edges }
}

export const unionFrag = (ctx: NfaBuilder, parts: readonly Nfa[]): Nfa => {
  const start = ctx.newState()
  const accept = ctx.newState()
  for (const p of parts) {
    addEdge(ctx.edges, start, p.start, null)
    addEdge(ctx.edges, p.accept, accept, null)
  }
  return { start, accept, edges: ctx.edges }
}

const starFrag = (ctx: NfaBuilder, inner: Nfa): Nfa => {
  const start = ctx.newState()
  const accept = ctx.newState()
  addEdge(ctx.edges, start, inner.start, null)
  addEdge(ctx.edges, start, accept, null)
  addEdge(ctx.edges, inner.accept, inner.start, null)
  addEdge(ctx.edges, inner.accept, accept, null)
  return { start, accept, edges: ctx.edges }
}

const plusFrag = (ctx: NfaBuilder, inner: Nfa): Nfa => {
  const start = ctx.newState()
  const accept = ctx.newState()
  addEdge(ctx.edges, start, inner.start, null)
  addEdge(ctx.edges, inner.accept, inner.start, null)
  addEdge(ctx.edges, inner.accept, accept, null)
  return { start, accept, edges: ctx.edges }
}

const optFrag = (ctx: NfaBuilder, inner: Nfa): Nfa => {
  const start = ctx.newState()
  const accept = ctx.newState()
  addEdge(ctx.edges, start, inner.start, null)
  addEdge(ctx.edges, start, accept, null)
  addEdge(ctx.edges, inner.accept, accept, null)
  return { start, accept, edges: ctx.edges }
}

const DIGIT_RANGES: readonly CharRange[] = [{ lo: 48, hi: 57 }]
const WORD_RANGES: readonly CharRange[] = [
  { lo: 48, hi: 57 },
  { lo: 65, hi: 90 },
  { lo: 95, hi: 95 },
  { lo: 97, hi: 122 },
]
const SPACE_RANGES: readonly CharRange[] = [{ lo: 32, hi: 32 }]
const MAX_NFA_STATES = 100_000

interface Unsupported {
  readonly unsupported: string
}
const unsupported = (construct: string): Unsupported => ({ unsupported: construct })
const isUnsupported = (value: object): value is Unsupported => "unsupported" in value

const classEscapes: Readonly<Record<"digit" | "word" | "space", readonly CharRange[]>> = { digit: DIGIT_RANGES, word: WORD_RANGES, space: SPACE_RANGES }

const characterRange = (node: AST.Character): CharRange | Unsupported =>
  // Without the u flag, `\q` means `q`. Such an escape is almost always a mistake, so it gives no proof.
  /^\\[A-Za-z]$/.test(node.raw) && !/^\\[fnrtv]$/.test(node.raw) ? unsupported(`escape ${node.raw}`) : { lo: node.value, hi: node.value }

const characterSetRanges = (node: AST.CharacterSet): readonly CharRange[] | Unsupported => {
  if (node.kind === "any") return [rangeAny()]
  if (node.kind === "property") return unsupported(`property escape ${node.raw}`)
  return node.negate ? invertRanges(classEscapes[node.kind]) : classEscapes[node.kind]
}

const characterClassRanges = (node: AST.CharacterClass): readonly CharRange[] | Unsupported => {
  const ranges: CharRange[] = []
  for (const element of node.elements) {
    if (element.type === "CharacterSet") {
      const set = characterSetRanges(element)
      if (isUnsupported(set)) return set
      ranges.push(...set)
    } else if (element.type === "Character" || element.type === "CharacterClassRange") {
      const lo = characterRange(element.type === "Character" ? element : element.min)
      const hi = characterRange(element.type === "Character" ? element : element.max)
      if (isUnsupported(lo)) return lo
      if (isUnsupported(hi)) return hi
      ranges.push({ lo: lo.lo, hi: hi.hi })
    } else return unsupported(`${element.type} ${element.raw}`)
  }
  return node.negate ? invertRanges(ranges) : ranges
}

const emptyFrag = (ctx: NfaBuilder): Nfa => {
  const state = ctx.newState()
  return { start: state, accept: state, edges: ctx.edges }
}

const sequence = (ctx: NfaBuilder, parts: readonly Nfa[]): Nfa => (parts.length === 0 ? emptyFrag(ctx) : parts.reduce((left, right) => concatFrag(ctx, left, right)))

/** Each repetition needs its own states, so the element is lowered once for each copy. */
const quantifierFrag = (ctx: NfaBuilder, node: AST.Quantifier): Nfa | Unsupported => {
  const { min, max } = node
  const copy = (): Nfa | Unsupported => elementFrag(ctx, node.element)
  const repeated = (wrap: (ctx: NfaBuilder, inner: Nfa) => Nfa): Nfa | Unsupported => {
    const inner = copy()
    return isUnsupported(inner) ? inner : wrap(ctx, inner)
  }
  if (max === Infinity && min === 1) return repeated(plusFrag)
  if (min > 12 || (max !== Infinity && max > 16)) return unsupported(`large quantifier ${node.raw}`)
  const parts: Nfa[] = []
  for (let i = 0; i < (max === Infinity ? min + 1 : max); i += 1) {
    const part = i < min ? copy() : repeated(max === Infinity ? starFrag : optFrag)
    if (isUnsupported(part)) return part
    parts.push(part)
  }
  return sequence(ctx, parts)
}

const elementFrag = (ctx: NfaBuilder, node: AST.Element): Nfa | Unsupported => {
  if (ctx.edges.length > MAX_NFA_STATES) return unsupported(`expansion to more than ${MAX_NFA_STATES} states`)
  switch (node.type) {
    case "Character": {
      const range = characterRange(node)
      return isUnsupported(range) ? range : rangesFrag(ctx, [range])
    }
    case "CharacterSet": {
      const ranges = characterSetRanges(node)
      return isUnsupported(ranges) ? ranges : rangesFrag(ctx, ranges)
    }
    case "CharacterClass": {
      const ranges = characterClassRanges(node)
      return isUnsupported(ranges) ? ranges : rangesFrag(ctx, ranges)
    }
    case "Group":
      if (node.modifiers !== null) return unsupported(`group modifiers ${node.modifiers.raw}`)
      return alternativesFrag(ctx, node.alternatives, false)
    case "CapturingGroup":
      return alternativesFrag(ctx, node.alternatives, false)
    case "Quantifier":
      return quantifierFrag(ctx, node)
    case "Assertion":
      return unsupported(node.kind === "start" || node.kind === "end" ? `mid-pattern anchor ${node.raw}` : `${node.kind} assertion ${node.raw}`)
    default:
      return unsupported(`${node.type} ${node.raw}`)
  }
}

const isAnchor = (node: AST.Element | undefined, kind: "start" | "end"): boolean => node?.type === "Assertion" && node.kind === kind

const alternativesFrag = (ctx: NfaBuilder, alternatives: readonly AST.Alternative[], topLevel: boolean): Nfa | Unsupported => {
  const branches: Nfa[] = []
  for (const { elements } of alternatives) {
    const starts = topLevel && isAnchor(elements[0], "start")
    const ends = topLevel && isAnchor(elements.at(-1), "end")
    const parts: Nfa[] = topLevel && !starts ? [sigmaStarFrag(ctx)] : []
    for (const element of elements.slice(starts ? 1 : 0, ends ? -1 : undefined)) {
      const part = elementFrag(ctx, element)
      if (isUnsupported(part)) return part
      parts.push(part)
    }
    if (topLevel && !ends) parts.push(sigmaStarFrag(ctx))
    branches.push(sequence(ctx, parts))
  }
  return branches.length === 1 ? branches[0]! : unionFrag(ctx, branches)
}

const parser = new RegExpParser()

/** Lower a flagless JavaScript pattern to an NFA. A construct outside the regular subset is named in `reason`. */
export const parseRegexInto = (ctx: NfaBuilder, pattern: string): { readonly ok: true; readonly nfa: Nfa } | { readonly ok: false; readonly reason: string } => {
  let ast: AST.Pattern
  try {
    ast = parser.parsePattern(pattern)
  } catch (error) {
    return { ok: false, reason: error instanceof Error ? error.message : String(error) }
  }
  const nfa = alternativesFrag(ctx, ast.alternatives, true)
  return isUnsupported(nfa) ? { ok: false, reason: `unsupported regex construct: ${nfa.unsupported}` } : { ok: true, nfa }
}
