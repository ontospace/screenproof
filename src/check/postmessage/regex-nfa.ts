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

const escapeClass = (ch: string): CharRange[] | string => {
  if (ch === "d") return [{ lo: 48, hi: 57 }]
  if (ch === "D") return invertRanges([{ lo: 48, hi: 57 }])
  if (ch === "w")
    return [
      { lo: 48, hi: 57 },
      { lo: 65, hi: 90 },
      { lo: 95, hi: 95 },
      { lo: 97, hi: 122 },
    ]
  if (ch === "W")
    return invertRanges([
      { lo: 48, hi: 57 },
      { lo: 65, hi: 90 },
      { lo: 95, hi: 95 },
      { lo: 97, hi: 122 },
    ])
  if (ch === "s") return [{ lo: 32, hi: 32 }]
  if (ch === "S") return invertRanges([{ lo: 32, hi: 32 }])
  if (ch === "n") return [{ lo: 10, hi: 10 }]
  if (ch === "r") return [{ lo: 13, hi: 13 }]
  if (ch === "t") return [{ lo: 9, hi: 9 }]
  if (ch === "f") return [{ lo: 12, hi: 12 }]
  if (ch === "v") return [{ lo: 11, hi: 11 }]
  if (ch === "0") return [{ lo: 0, hi: 0 }]
  if (/^[1-9]$/.test(ch)) return `unsupported backreference \\${ch}`
  if (/^[A-Za-z]$/.test(ch)) return `unsupported escape \\${ch}`
  const code = ch.charCodeAt(0)
  return [{ lo: code, hi: code }]
}

const isHexDigit = (ch: string | undefined): boolean => ch !== undefined && /^[0-9a-fA-F]$/.test(ch)

const isBareQuantifierStart = (src: string, pos: number): boolean => {
  const ch = src[pos]
  if (ch === "*" || ch === "+" || ch === "?") return true
  if (ch === "{") return /^\{\d+(?:,\d*)?\}/.test(src.slice(pos))
  return false
}

/** Parse a safe regular-language subset into an NFA fragment (no backreferences/lookaround). */
export const parseRegexInto = (ctx: NfaBuilder, pattern: string): { readonly ok: true; readonly nfa: Nfa } | { readonly ok: false; readonly reason: string } => {
  let pos = 0
  const src = pattern

  const parseEscapeAt = (): { readonly ranges: CharRange[]; readonly isSingleCode?: number } | string => {
    const esc = src[pos]
    if (esc === undefined) return "dangling escape"
    if (esc === "x") {
      const h = src.slice(pos + 1, pos + 3)
      if (h.length !== 2 || !isHexDigit(h[0]) || !isHexDigit(h[1])) return "invalid \\xHH escape"
      pos += 3
      const code = Number.parseInt(h, 16)
      return { ranges: [{ lo: code, hi: code }], isSingleCode: code }
    }
    if (esc === "u") {
      const h = src.slice(pos + 1, pos + 5)
      if (h.length !== 4 || !/^[0-9a-fA-F]{4}$/.test(h)) return "invalid \\uHHHH escape"
      pos += 5
      const code = Number.parseInt(h, 16)
      return { ranges: [{ lo: code, hi: code }], isSingleCode: code }
    }
    if (esc === "0" && pos + 1 < src.length && /^[0-9]$/.test(src[pos + 1]!)) {
      return "unsupported octal escape"
    }
    const expanded = escapeClass(esc)
    if (typeof expanded === "string") return expanded
    pos += 1
    if (esc === "d" || esc === "D" || esc === "w" || esc === "W" || esc === "s" || esc === "S") {
      return { ranges: expanded }
    }
    return { ranges: expanded, isSingleCode: expanded[0]?.lo }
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
        const parsed = parseEscapeAt()
        if (typeof parsed === "string") return parsed
        if (parsed.isSingleCode === undefined) {
          for (const r of parsed.ranges) ranges.push(r)
          continue
        }
        lo = parsed.isSingleCode
      } else {
        lo = src.charCodeAt(pos)
        pos += 1
      }
      if (src[pos] === "-" && pos + 1 < src.length && src[pos + 1] !== "]") {
        pos += 1
        let hi: number
        if (src[pos] === "\\") {
          pos += 1
          const parsedHi = parseEscapeAt()
          if (typeof parsedHi === "string") return parsedHi
          if (parsedHi.isSingleCode === undefined) return "character class range cannot end with class escape"
          hi = parsedHi.isSingleCode
        } else {
          hi = src.charCodeAt(pos)
          pos += 1
        }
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
    const limit = endIdx
    pos = startIdx
    const savedLimit = replayLimit
    replayLimit = limit
    const parsed = parseAtom()
    pos = saved
    replayLimit = savedLimit
    return parsed
  }

  let replayLimit = src.length

  const parseAtom = (): Nfa | string => {
    if (pos >= replayLimit) return { start: ctx.newState(), accept: -1, edges: ctx.edges }
    const ch = src[pos]
    if (ch === undefined) return { start: ctx.newState(), accept: -1, edges: ctx.edges }
    if (ch === "(") {
      pos += 1
      if (src[pos] === "?" && src[pos + 1] === ":") {
        pos += 2
      } else if (src[pos] === "?") {
        return "unsupported regex group extension"
      }
      const inner = parseAlternation(false)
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
      const parsed = parseEscapeAt()
      if (typeof parsed === "string") return parsed
      return rangesFrag(ctx, parsed.ranges)
    }
    if (isBareQuantifierStart(src, pos)) return `unexpected bare quantifier '${ch}'`
    if (ch === "^" || ch === "$") return "unsupported mid-pattern anchor"
    pos += 1
    return literalFrag(ctx, ch)
  }

  const consumeOptionalLazy = (): void => {
    if (pos < replayLimit && src[pos] === "?") pos += 1
  }

  const parseQuantified = (): Nfa | string => {
    const atomStart = pos
    const atom = parseAtom()
    if (typeof atom === "string") return atom
    const atomEnd = pos
    if (pos >= replayLimit) return atom
    const q = src[pos]
    if (q === "*") {
      pos += 1
      consumeOptionalLazy()
      return starFrag(ctx, atom)
    }
    if (q === "+") {
      pos += 1
      consumeOptionalLazy()
      return plusFrag(ctx, atom)
    }
    if (q === "?") {
      pos += 1
      consumeOptionalLazy()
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
      if (max !== null && max < min) return `invalid quantifier range {${body}}`
      if (min > 12 || (max !== null && max > 16)) return `quantifier too large {${body}}`
      pos = close + 1
      consumeOptionalLazy()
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

  const parseSeq = (topLevel: boolean): Nfa | string => {
    let branchAnchorStart = false
    let branchAnchorEnd = false
    if (topLevel && src[pos] === "^") {
      branchAnchorStart = true
      pos += 1
    }
    const items: Nfa[] = []
    while (pos < replayLimit && src[pos] !== "|" && src[pos] !== ")") {
      if (topLevel && src[pos] === "$") {
        const nextCh = src[pos + 1]
        if (nextCh === undefined || nextCh === "|") {
          branchAnchorEnd = true
          pos += 1
          break
        }
        return "unsupported mid-pattern anchor"
      }
      const q = parseQuantified()
      if (typeof q === "string") return q
      if (q.accept === -1) break
      items.push(q)
    }
    let acc: Nfa
    if (items.length === 0) {
      const s = ctx.newState()
      acc = { start: s, accept: s, edges: ctx.edges }
    } else {
      acc = items[0]!
      for (let i = 1; i < items.length; i += 1) {
        const next = items[i]
        if (next !== undefined) acc = concatFrag(ctx, acc, next)
      }
    }
    if (topLevel) {
      if (!branchAnchorStart) acc = concatFrag(ctx, sigmaStarFrag(ctx), acc)
      if (!branchAnchorEnd) acc = concatFrag(ctx, acc, sigmaStarFrag(ctx))
    }
    return acc
  }

  const parseAlternation = (topLevel: boolean): Nfa | string => {
    const first = parseSeq(topLevel)
    if (typeof first === "string") return first
    const parts: Nfa[] = [first]
    while (pos < replayLimit && src[pos] === "|") {
      pos += 1
      const next = parseSeq(topLevel)
      if (typeof next === "string") return next
      parts.push(next)
    }
    return parts.length === 1 ? first : unionFrag(ctx, parts)
  }

  const body = parseAlternation(true)
  if (typeof body === "string") return { ok: false, reason: body }
  if (pos < src.length) return { ok: false, reason: `unexpected token '${src[pos]}' at position ${pos}` }
  return { ok: true, nfa: body }
}
