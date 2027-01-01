import { LanguageLimit } from "./language"
import type { Alphabet } from "./patterns"

// ECMAScript Canonicalize in non-Unicode mode. Each input position is one
// UTF-16 unit, including a lone surrogate. A fold never moves the next offset.
export const canonical = (unit: string): string => {
  const upper = unit.toUpperCase()
  return upper.length !== 1 || (unit.charCodeAt(0) >= 128 && upper.charCodeAt(0) < 128) ? unit : upper
}
export const fold = (word: string): string => word.split("").map(canonical).join("")

const high = 0xd800
const low = 0xdc00
export const isHigh = (c: string): boolean => c.charCodeAt(0) >= high && c.charCodeAt(0) < low
export const isLow = (c: string): boolean => c.charCodeAt(0) >= low && c.charCodeAt(0) < 0xe000

const astralSignatures = (tests: readonly ((symbol: string) => boolean)[]): string[] => {
  if (!tests.length) return []
  if (tests.length > 32) throw new LanguageLimit("Unicode alphabet partition budget reached.")
  // A high surrogate can substitute for another iff all low partners yield
  // the same class. Low surrogates use the transposed relation.
  const result = Array<string>(2048).fill("")
  for (const test of tests) {
    const bits = new Uint16Array(2048 * 64)
    for (let i = 0; i < 1024; i++)
      for (let j = 0; j < 1024; j++) {
        if (!test(String.fromCharCode(high + i, low + j))) continue
        const a = i * 64 + (j >> 4),
          b = (1024 + j) * 64 + (i >> 4)
        bits[a] = bits[a]! | (1 << (j & 15))
        bits[b] = bits[b]! | (1 << (i & 15))
      }
    for (let i = 0; i < 2048; i++) result[i] += String.fromCharCode(...bits.subarray(i * 64, (i + 1) * 64))
  }
  return result
}

export const alphabetPartition = (insensitive: boolean): Alphabet & { readonly representatives: () => string[] } => {
  const literalUnits = new Set<string>()
  const predicates: ((symbol: string) => boolean)[] = []
  const supplementary: ((symbol: string) => boolean)[] = []
  return {
    literal: (word) => {
      for (let i = 0; i < word.length; i++) literalUnits.add(word[i]!)
    },
    distinguish: (test, unicode) => {
      predicates.push(test)
      if (unicode) supplementary.push(test)
    },
    representatives: () => {
      if (predicates.length > 512) throw new LanguageLimit("Alphabet predicate budget reached.")
      const pairs = astralSignatures(supplementary)
      const groups = new Map<string, string>()
      const folded = new Set(insensitive ? [...literalUnits].map(canonical) : [])
      const keep = new Set(literalUnits)
      // Every transition that can be buffered or emitted by a rewrite has
      // its own class. All other units are copied through in input order.
      const add = (c: string) => {
        if (keep.has(c)) return
        if (insensitive && folded.has(canonical(c))) {
          keep.add(c)
          return
        }
        let signature = isHigh(c) ? "H" : isLow(c) ? "L" : "B"
        for (const test of predicates) signature += test(c) ? "1" : "0"
        if (signature[0] !== "B") signature += pairs[c.charCodeAt(0) - high] ?? ""
        if (!groups.has(signature)) groups.set(signature, c)
      }
      add("a")
      for (let unit = 0; unit < 65536; unit++) add(String.fromCharCode(unit))
      return [...keep, ...groups.values()]
    },
  }
}
