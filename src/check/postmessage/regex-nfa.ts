// lemmascript-exempt(io-adapter): Thompson NFA builder and safe regular-language parser for the pure-TS origin DFA refuter.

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

const escapeClass = (ch: string): CharRange[] => {
  if (ch === "d") return [{ lo: 48, hi: 57 }]
  if (ch === "w")
    return [
      { lo: 48, hi: 57 },
      { lo: 65, hi: 90 },
      { lo: 95, hi: 95 },
      { lo: 97, hi: 122 },
    ]
  if (ch === "s") return [{ lo: 32, hi: 32 }]
  const code = ch.charCodeAt(0)
  return [{ lo: code, hi: code }]
}

/** Parse a safe regular-language subset into an NFA fragment (no backreferences/lookaround). */
export const parseRegexInto = (ctx: NfaBuilder, pattern: string): { readonly ok: true; readonly nfa: Nfa } | { readonly ok: false; readonly reason: string } => {
  let pos = 0
  let anchorStart = false
  let anchorEnd = false
  let src = pattern
  if (src.startsWith("^")) {
    anchorStart = true
    src = src.slice(1)
  }
  if (src.endsWith("$") && !src.endsWith("\\$")) {
    anchorEnd = true
    src = src.slice(0, -1)
  }

  const parseCharClass = (): CharRange[] | string => {
    pos += 1
    let negated = false
    if (src[pos] === "^") {
      negated = true
      pos += 1
    }
    const ranges: CharRange[] = []
    while (pos < src.length && src[pos] !== "]") {
      let lo: number
      if (src[pos] === "\\") {
        pos += 1
        const esc = src[pos]
        if (esc === undefined) return "dangling escape in character class"
        const expanded = escapeClass(esc)
        if (expanded.length > 1 || esc === "d" || esc === "w" || esc === "s") {
          for (const r of expanded) ranges.push(r)
          pos += 1
          continue
        }
        lo = esc.charCodeAt(0)
        pos += 1
      } else {
        lo = src.charCodeAt(pos)
        pos += 1
      }
      if (src[pos] === "-" && pos + 1 < src.length && src[pos + 1] !== "]") {
        pos += 1
        const hi = src.charCodeAt(pos)
        pos += 1
        ranges.push({ lo: Math.min(lo, hi), hi: Math.max(lo, hi) })
      } else {
        ranges.push({ lo, hi: lo })
      }
    }
    if (src[pos] !== "]") return "unterminated character class"
    pos += 1
    return negated ? invertRanges(ranges) : ranges
  }

  const cloneByReplay = (startIdx: number, endIdx: number): Nfa | string => {
    const saved = pos
    pos = startIdx
    const savedSrc = src
    src = savedSrc.slice(0, endIdx)
    const parsed = parseAtom()
    pos = saved
    src = savedSrc
    return parsed
  }

  const parseAtom = (): Nfa | string => {
    const ch = src[pos]
    if (ch === undefined) return { start: ctx.newState(), accept: -1, edges: ctx.edges }
    if (ch === "(") {
      pos += 1
      if (src[pos] === "?" && src[pos + 1] === ":") {
        pos += 2
      } else if (src[pos] === "?") {
        return "unsupported regex group extension"
      }
      const inner = parseAlternation()
      if (typeof inner === "string") return inner
      if (src[pos] !== ")") return "unterminated group"
      pos += 1
      return inner
    }
    if (ch === "[") {
      const ranges = parseCharClass()
      if (typeof ranges === "string") return ranges
      return rangesFrag(ctx, ranges)
    }
    if (ch === ".") {
      pos += 1
      return rangesFrag(ctx, [rangeAny()])
    }
    if (ch === "\\") {
      pos += 1
      const esc = src[pos]
      if (esc === undefined) return "dangling escape"
      pos += 1
      return rangesFrag(ctx, escapeClass(esc))
    }
    if (ch === "^" || ch === "$") return "unsupported mid-pattern anchor"
    pos += 1
    return literalFrag(ctx, ch)
  }

  const parseQuantified = (): Nfa | string => {
    const atomStart = pos
    const atom = parseAtom()
    if (typeof atom === "string") return atom
    const atomEnd = pos
    const q = src[pos]
    if (q === "*") {
      pos += 1
      return starFrag(ctx, atom)
    }
    if (q === "+") {
      pos += 1
      return plusFrag(ctx, atom)
    }
    if (q === "?") {
      pos += 1
      return optFrag(ctx, atom)
    }
    if (q === "{") {
      const close = src.indexOf("}", pos + 1)
      if (close === -1) return "unterminated quantifier"
      const body = src.slice(pos + 1, close)
      const match = /^(\d+)(?:,(\d*))?$/.exec(body)
      if (match === null) return `unsupported quantifier {${body}}`
      const min = Number(match[1])
      const maxStr = match[2]
      const max = maxStr === undefined ? min : maxStr === "" ? null : Number(maxStr)
      if (min > 12 || (max !== null && max > 16)) return `quantifier too large {${body}}`
      pos = close + 1
      let acc: Nfa | undefined = min >= 1 ? atom : undefined
      for (let i = 1; i < min; i += 1) {
        const copy = cloneByReplay(atomStart, atomEnd)
        if (typeof copy === "string") return copy
        acc = acc === undefined ? copy : concatFrag(ctx, acc, copy)
      }
      if (max === null) {
        const copy = cloneByReplay(atomStart, atomEnd)
        if (typeof copy === "string") return copy
        const tail = starFrag(ctx, copy)
        return acc === undefined ? tail : concatFrag(ctx, acc, tail)
      }
      for (let i = min; i < max; i += 1) {
        const copy = cloneByReplay(atomStart, atomEnd)
        if (typeof copy === "string") return copy
        const tail = optFrag(ctx, copy)
        acc = acc === undefined ? tail : concatFrag(ctx, acc, tail)
      }
      if (acc === undefined) {
        const s = ctx.newState()
        return { start: s, accept: s, edges: ctx.edges }
      }
      return acc
    }
    return atom
  }

  const parseSeq = (): Nfa | string => {
    const items: Nfa[] = []
    while (pos < src.length && src[pos] !== "|" && src[pos] !== ")") {
      const q = parseQuantified()
      if (typeof q === "string") return q
      if (q.accept === -1) break
      items.push(q)
    }
    if (items.length === 0) {
      const s = ctx.newState()
      return { start: s, accept: s, edges: ctx.edges }
    }
    let acc = items[0]
    if (acc === undefined) {
      const s = ctx.newState()
      return { start: s, accept: s, edges: ctx.edges }
    }
    for (let i = 1; i < items.length; i += 1) {
      const next = items[i]
      if (next !== undefined) acc = concatFrag(ctx, acc, next)
    }
    return acc
  }

  const parseAlternation = (): Nfa | string => {
    const first = parseSeq()
    if (typeof first === "string") return first
    const parts: Nfa[] = [first]
    while (src[pos] === "|") {
      pos += 1
      const next = parseSeq()
      if (typeof next === "string") return next
      parts.push(next)
    }
    return parts.length === 1 ? first : unionFrag(ctx, parts)
  }

  let body = parseAlternation()
  if (typeof body === "string") return { ok: false, reason: body }
  if (!anchorStart) body = concatFrag(ctx, sigmaStarFrag(ctx), body)
  if (!anchorEnd) body = concatFrag(ctx, body, sigmaStarFrag(ctx))
  return { ok: true, nfa: body }
}
