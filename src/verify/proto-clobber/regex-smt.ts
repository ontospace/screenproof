// Lowers a regular expression literal to SMT-LIB over the parsed pattern. Each answer is exact, because a guard can
// be negated. A construct that has no exact form here gives no answer, so the guard gets no credit.
import { RegExpParser, visitRegExpAST, type AST } from "@eslint-community/regexpp"
import { parseGrammar, type Grammar, type Pattern, type Range } from "../../frameworks/web/js/regex-grammar"

const parser = new RegExpParser({ ecmaVersion: 2025 })

const parseLiteral = (text: string): AST.RegExpLiteral | undefined => {
  try {
    return parser.parseLiteral(text)
  } catch {
    return undefined
  }
}

const SURROGATES = 0xd800
/** With the u or v flag, a pattern reads code points, but the SMT string holds UTF-16 code units. Both agree below the surrogates. */
const agrees = (grammar: Grammar, ranges: readonly Range[]): boolean => !grammar.unicode || ranges.every(([, to]) => to < SURROGATES)

const char = (code: number): string => `"\\u{${code.toString(16)}}"`
const join = (op: string, items: readonly string[]): string => (items.length === 1 ? items[0]! : `(${op} ${items.join(" ")})`)
const rangesSmt = (ranges: readonly Range[]): string =>
  ranges.length === 0
    ? "re.none"
    : join(
        "re.union",
        ranges.map(([from, to]) => (from === to ? `(str.to_re ${char(from)})` : `(re.range ${char(from)} ${char(to)})`))
      )

const all = (items: readonly (string | undefined)[]): readonly string[] | undefined => (items.includes(undefined) ? undefined : (items as readonly string[]))

/** The language of a pattern without anchors. */
const languageOf = (grammar: Grammar, tree: Pattern): string | undefined => {
  if (tree.kind === "empty") return `(str.to_re "")`
  if (tree.kind === "char") return agrees(grammar, tree.ranges) ? rangesSmt(tree.ranges) : undefined
  if (tree.kind === "anchor") return undefined
  if (tree.kind === "repeat") {
    const child = languageOf(grammar, tree.child)
    if (child === undefined) return undefined
    if (tree.max !== Infinity) return `((_ re.loop ${tree.min} ${tree.max}) ${child})`
    return tree.min === 0 ? `(re.* ${child})` : tree.min === 1 ? `(re.+ ${child})` : `(re.++ ((_ re.loop ${tree.min} ${tree.min}) ${child}) (re.* ${child}))`
  }
  const children = all(tree.children.map((child) => languageOf(grammar, child)))
  return children === undefined ? undefined : join(tree.kind === "alt" ? "re.union" : "re.++", children)
}

/** All strings in which the pattern finds a match. An anchor belongs only to its own alternative. */
const searchLanguage = (grammar: Grammar, tree: Pattern): string | undefined => {
  if (tree.kind === "alt") {
    const children = all(tree.children.map((child) => searchLanguage(grammar, child)))
    return children === undefined ? undefined : join("re.union", children)
  }
  const items = tree.kind === "seq" ? tree.children : [tree]
  const isAnchor = (item: Pattern | undefined, where: "start" | "end"): boolean => item?.kind === "anchor" && item.where === where
  const from = isAnchor(items[0], "start") ? 1 : 0
  const to = items.length > from && isAnchor(items.at(-1), "end") ? items.length - 1 : items.length
  const body = all(items.slice(from, to).map((item) => languageOf(grammar, item)))
  return body === undefined
    ? undefined
    : join("re.++", [...(from > 0 ? [] : ["re.all"]), ...(body.length > 0 ? body : [`(str.to_re "")`]), ...(to < items.length ? [] : ["re.all"])])
}

/** SMT-LIB condition that is true exactly when `literal.test(k)` is true. */
export const regexTestClause = (text: string): string | undefined => {
  const literal = parseLiteral(text)
  if (literal === undefined || literal.flags.sticky || literal.flags.multiline) return undefined
  const grammar = parseGrammar(literal.pattern.raw, literal.flags.raw)
  const language = typeof grammar === "string" ? undefined : searchLanguage(grammar, grammar.tree)
  return language === undefined ? undefined : `(str.in_re k ${language})`
}

const complement = (ranges: readonly Range[], maximum: number): readonly Range[] => {
  const out: Range[] = []
  let next = 0
  for (const [from, to] of ranges.toSorted((a, b) => a[0] - b[0])) {
    if (next < from) out.push([next, from - 1])
    next = Math.max(next, to + 1)
  }
  return next <= maximum ? [...out, [next, maximum]] : out
}

/** The characters that a global replacement with an empty string removes, if the pattern removes each of them everywhere. */
const removedCharacters = (tree: Pattern): readonly Range[] | undefined => {
  if (tree.kind === "char") return tree.ranges
  if (tree.kind !== "repeat" || tree.child.kind !== "char" || tree.min > 1 || tree.max < 1) return undefined
  // A lazy repeat that accepts zero characters removes nothing.
  return tree.min === 1 || tree.greedy ? tree.child.ranges : undefined
}

/** SMT-LIB condition on the result `k` of a replacement of `literal` with an empty string. */
export const regexRemovalClause = (text: string): string | undefined => {
  const literal = parseLiteral(text)
  if (literal === undefined || !literal.flags.global || literal.flags.sticky) return undefined
  const grammar = parseGrammar(literal.pattern.raw, literal.flags.raw)
  const removed = typeof grammar === "string" ? undefined : removedCharacters(grammar.tree)
  if (typeof grammar === "string" || removed === undefined) return undefined
  const kept = complement(removed, grammar.maxCode)
  return agrees(grammar, kept) ? `(str.in_re k (re.* ${rangesSmt(kept)}))` : undefined
}

/** Numbers of the capturing groups that can never hold `word`. */
export const groupsExcluding = (text: string, word: string): readonly number[] => {
  const literal = parseLiteral(text)
  if (literal === undefined) return []
  const groups: AST.CapturingGroup[] = []
  const contextual = new Set<AST.CapturingGroup>()
  const open: AST.CapturingGroup[] = []
  // The text around a group can change what these match. Then the group alone does not show its language.
  const depends = (): void => open.forEach((group) => contextual.add(group))
  visitRegExpAST(literal.pattern, {
    onCapturingGroupEnter: (group) => {
      groups.push(group)
      open.push(group)
    },
    onCapturingGroupLeave: () => void open.pop(),
    onAssertionEnter: depends,
    onBackreferenceEnter: depends,
  })
  const { ignoreCase, dotAll, unicode, unicodeSets } = literal.flags
  const flags = `${ignoreCase ? "i" : ""}${dotAll ? "s" : ""}${unicode ? "u" : ""}${unicodeSets ? "v" : ""}`
  return groups.flatMap((group, index) => {
    if (contextual.has(group)) return []
    return new RegExp(`^(?:${group.alternatives.map(({ raw }) => raw).join("|")})$`, flags).test(word) ? [] : [index + 1]
  })
}
