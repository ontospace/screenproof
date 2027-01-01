import { RegExpParser, type AST } from "@eslint-community/regexpp"

export type Range = readonly [number, number]
export type Pattern =
  | { readonly kind: "empty" }
  | { readonly kind: "char"; readonly ranges: readonly Range[] }
  | { readonly kind: "anchor"; readonly where: "start" | "end" | "word" | "not-word" }
  | { readonly kind: "seq" | "alt"; readonly children: readonly Pattern[] }
  | { readonly kind: "repeat"; readonly child: Pattern; readonly min: number; readonly max: number; readonly greedy: boolean }

export interface Grammar {
  readonly tree: Pattern
  readonly unicode: boolean
  readonly multiline: boolean
  readonly carriesCaptures: boolean
  readonly maxCode: number
  readonly wordCharacters: readonly Range[]
}
const empty: Pattern = { kind: "empty" }
const ws: readonly Range[] = [
  [9, 13],
  [32, 32],
  [160, 160],
  [0x1680, 0x1680],
  [0x2000, 0x200a],
  [0x2028, 0x2029],
  [0x202f, 0x202f],
  [0x205f, 0x205f],
  [0x3000, 0x3000],
  [0xfeff, 0xfeff],
]
const digits: readonly Range[] = [[48, 57]]
const words: readonly Range[] = [...digits, [65, 90], [95, 95], [97, 122]]
const lineTerms: readonly Range[] = [
  [10, 10],
  [13, 13],
  [0x2028, 0x2029],
]
export const inRanges = (ranges: readonly Range[], code: number): boolean => ranges.some(([from, to]) => from <= code && code <= to)
const one = (code: number): readonly Range[] => [[code, code]]

const normalize = (raw: readonly Range[]): Range[] => {
  const sorted = raw.toSorted((a, b) => a[0] - b[0])
  const out: Range[] = []
  for (const [lo, hi] of sorted) {
    const previous = out.at(-1)
    if (previous !== undefined && lo <= previous[1] + 1) out[out.length - 1] = [previous[0], Math.max(previous[1], hi)]
    else out.push([lo, hi])
  }
  return out
}
const complement = (ranges: readonly Range[], max: number): Range[] => {
  const out: Range[] = []
  let start = 0
  for (const [lo, hi] of normalize(ranges)) {
    if (start < lo) out.push([start, lo - 1])
    start = Math.max(start, hi + 1)
  }
  if (start <= max) out.push([start, max])
  return out
}
const group = (kind: "seq" | "alt", children: readonly Pattern[]): Pattern => (children.length === 0 ? empty : children.length === 1 ? children[0]! : { kind, children })
const parser = new RegExpParser({ ecmaVersion: 2025 })
const tables = new Map<string, readonly Range[]>()

// Character-class membership is a primitive of the selected host Unicode
// profile. The expression is one validated AST atom on one code point; it
// cannot contain a quantified pattern, backreference, or lookaround.
const classTable = (atom: string, flags: string, maximum: number): readonly Range[] => {
  const key = `${flags}:${atom}`
  const cached = tables.get(key)
  if (cached !== undefined) return cached
  const probe = new RegExp(`^(?:${atom})$`, flags)
  const ranges: Range[] = []
  let start = -1
  for (let cp = 0; cp <= maximum; cp++) {
    if (probe.test(String.fromCodePoint(cp))) {
      if (start < 0) start = cp
    } else if (start >= 0) {
      ranges.push([start, cp - 1])
      start = -1
    }
  }
  if (start >= 0) ranges.push([start, maximum])
  if (tables.size >= 80) tables.delete(tables.keys().next().value!)
  tables.set(key, ranges)
  return ranges
}

export const parseGrammar = (source: string, flags: string): Grammar | string => {
  if (source.length > 600) return "The pattern exceeded 600 UTF-16 code units."
  try {
    const options = parser.parseFlags(flags)
    const unicode = options.unicode || options.unicodeSets
    const max = unicode ? 0x10ffff : 0xffff
    const classFlags = `${options.ignoreCase ? "i" : ""}${options.unicodeSets ? "v" : options.unicode ? "u" : ""}${options.dotAll ? "s" : ""}`
    const root = parser.parsePattern(source, 0, source.length, { unicode: options.unicode, unicodeSets: options.unicodeSets })
    let captures = false,
      count = 0,
      classes = 0
    const members = (node: AST.CharacterClassElement | AST.CharacterSet): readonly Range[] => {
      if (node.type === "Character") return one(node.value)
      if (node.type === "CharacterClassRange") return [[node.min.value, node.max.value]]
      if (node.type !== "CharacterSet") throw new Error("Unicode set expressions or string-valued classes need additional language lowering.")
      if (node.kind === "any") return options.dotAll ? [[0, max]] : complement(lineTerms, max)
      if (node.kind === "property") {
        if (node.strings || ++classes > 12) throw new Error("The pattern has a string-valued Unicode property or exceeds the 12-table limit.")
        return classTable(node.raw, classFlags, max)
      }
      const ranges = node.kind === "digit" ? digits : node.kind === "space" ? ws : words
      return node.negate ? complement(ranges, max) : ranges
    }
    const alternatives = (items: readonly AST.Alternative[], depth: number): Pattern =>
      group(
        "alt",
        items.map((item) =>
          group(
            "seq",
            item.elements.map((node) => emit(node, depth))
          )
        )
      )
    const emit = (node: AST.Element, depth: number): Pattern => {
      if (++count > 120 || depth > 16) throw new Error("The regular-pattern tree exceeds 120 terms or 16 nested groups.")
      if (node.type === "Group" || node.type === "CapturingGroup") {
        if (node.type === "CapturingGroup") captures = true
        else if (node.modifiers !== null) throw new Error("Inline RegExp flags need a per-group character profile.")
        return alternatives(node.alternatives, depth + 1)
      }
      if (node.type === "Quantifier") {
        if (node.min > 40 || (Number.isFinite(node.max) && node.max > 40)) throw new Error("A bounded repetition exceeds 40 copies.")
        return { kind: "repeat", child: emit(node.element, depth + 1), min: node.min, max: node.max, greedy: node.greedy }
      }
      if (node.type === "Assertion") {
        if (node.kind === "start" || node.kind === "end") return { kind: "anchor", where: node.kind }
        if (node.kind === "word") return { kind: "anchor", where: node.negate ? "not-word" : "word" }
        throw new Error("Lookaround requires explicit assertion automata.")
      }
      if (node.type === "Backreference" || node.type === "ExpressionCharacterClass")
        throw new Error("Backreferences or Unicode set expressions lie outside the regular-pattern grammar.")
      if (node.type === "CharacterClass" && node.unicodeSets) throw new Error("Unicode Sets character classes can match strings and need separate transitions.")
      if (options.ignoreCase) {
        if (++classes > 12) throw new Error("The pattern exceeds 12 case-folded character tables.")
        return { kind: "char", ranges: classTable(node.raw, classFlags, max) }
      }
      if (node.type === "CharacterClass") {
        const ranges = node.elements.flatMap(members)
        return { kind: "char", ranges: node.negate ? complement(ranges, max) : normalize(ranges) }
      }
      return { kind: "char", ranges: members(node) }
    }
    const tree = alternatives(root.alternatives, 0)
    const wordCharacters = options.ignoreCase && unicode ? classTable("\\w", classFlags, max) : words
    return { tree, unicode, multiline: options.multiline, carriesCaptures: captures, maxCode: max, wordCharacters }
  } catch (error) {
    return error instanceof Error ? error.message : "Pattern lowering failed."
  }
}

export const endOffsets = (grammar: Grammar, text: string): number[] => {
  const memo = new Map<Pattern, Map<number, readonly number[]>>()
  const char = (i: number): number => (grammar.unicode ? (text.codePointAt(i) ?? -1) : i < text.length ? text.charCodeAt(i) : -1)
  const word = (i: number): boolean => inRanges(grammar.wordCharacters, i < 0 ? -1 : char(i))
  const evaluate = (tree: Pattern, i: number): readonly number[] => {
    const entries = memo.get(tree) ?? new Map<number, readonly number[]>()
    memo.set(tree, entries)
    const saved = entries.get(i)
    if (saved !== undefined) return saved
    let ends: readonly number[]
    if (tree.kind === "empty") ends = [i]
    else if (tree.kind === "char") {
      const c = char(i)
      ends = inRanges(tree.ranges, c) ? [i + (c > 0xffff ? 2 : 1)] : []
    } else if (tree.kind === "anchor") {
      const valid =
        tree.where === "start"
          ? i === 0 || (grammar.multiline && inRanges(lineTerms, char(i - 1)))
          : tree.where === "end"
            ? i === text.length || (grammar.multiline && inRanges(lineTerms, char(i)))
            : (word(i - 1) !== word(i)) === (tree.where === "word")
      ends = valid ? [i] : []
    } else if (tree.kind === "alt") ends = tree.children.flatMap((child) => evaluate(child, i))
    else if (tree.kind === "seq") ends = tree.children.reduce<readonly number[]>((positions, child) => [...new Set(positions.flatMap((end) => evaluate(child, end)))], [i])
    else if (tree.kind === "repeat") {
      const states = new Map<string, readonly number[]>()
      const expand = (offset: number, count: number): readonly number[] => {
        const key = `${offset}:${count}`
        const prior = states.get(key)
        if (prior !== undefined) return prior
        const own = count >= tree.min ? [offset] : []
        const next = count >= tree.max ? [] : evaluate(tree.child, offset).flatMap((end) => (end === offset && count >= tree.min ? [] : expand(end, count + 1)))
        const merged = [...new Set(tree.greedy ? [...next, ...own] : [...own, ...next])]
        states.set(key, merged)
        return merged
      }
      ends = expand(i, 0)
    } else ends = []
    const unique = [...new Set(ends)]
    entries.set(i, unique)
    return unique
  }
  return Array.from({ length: text.length + 1 }, (_, i) => evaluate(grammar.tree, i)[0] ?? -1)
}
