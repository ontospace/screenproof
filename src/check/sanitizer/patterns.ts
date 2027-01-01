import { RegExpParser, type AST } from "@eslint-community/regexpp"
import { Derivatives, LanguageLimit, type Language } from "./language"

export interface Alphabet {
  readonly literal: (word: string) => void
  readonly distinguish: (test: (symbol: string) => boolean, unicode: boolean) => void
}

type Modes = { readonly insensitive: boolean; readonly dotAll: boolean; readonly multiline: boolean; readonly unicode: boolean }
const withModifiers = (modes: Modes, node: AST.Group): Modes => {
  const modifier = node.modifiers
  if (!modifier) return modes
  return {
    insensitive: modifier.add.ignoreCase || (modes.insensitive && !modifier.remove?.ignoreCase),
    dotAll: modifier.add.dotAll || (modes.dotAll && !modifier.remove?.dotAll),
    multiline: modifier.add.multiline || (modes.multiline && !modifier.remove?.multiline),
    unicode: modes.unicode,
  }
}

/** Compile the accepted suffix language. A forward assertion constrains
 * the very same unread suffix as its continuation. A negated assertion takes
 * the complement before intersection. No user expression runs as code. */
export const compilePattern = (pattern: RegExp, d: Derivatives, alphabet: Alphabet): Language => {
  const flags: Modes = { insensitive: pattern.ignoreCase, dotAll: pattern.dotAll, multiline: pattern.multiline, unicode: pattern.unicode }
  if (pattern.unicodeSets) throw new LanguageLimit("Unicode sets with string-valued alternatives need a word alphabet.")
  const ast = new RegExpParser().parsePattern(pattern.source, 0, pattern.source.length, { unicode: flags.unicode })

  const atom = (node: AST.Character | AST.CharacterClass | AST.CharacterSet, mode: Modes) => {
    if (node.type === "Character" && !mode.insensitive) {
      const symbol = String.fromCodePoint(node.value)
      alphabet.literal(symbol)
      return d.letter("literal/" + symbol, (c) => c === symbol)
    }
    // Only a single parsed alphabet predicate is delegated to the host,
    // e.g. a character class. Sequences and repetition use the automaton.
    const modifiers = (mode.unicode ? "u" : "") + (mode.insensitive ? "i" : "") + (mode.dotAll ? "s" : "")
    const unit = new RegExp("^(?:" + node.raw + ")$", modifiers)
    const accepts = (c: string) => unit.test(c)
    alphabet.distinguish(accepts, mode.unicode)
    return d.letter("atom/" + unit.toString(), accepts)
  }
  const alternatives = (nodes: readonly AST.Alternative[], tail: Language, mode: Modes, insideRepeat = false): Language =>
    d.union(nodes.map((n) => sequence(n.elements, tail, mode, insideRepeat)))
  const element = (node: AST.Element, tail: Language, mode: Modes, insideRepeat: boolean): Language => {
    switch (node.type) {
      case "Assertion": {
        if (insideRepeat) throw new LanguageLimit("A repeated zero-width condition needs a position automaton.")
        if (node.kind === "end" && !mode.multiline) return tail.nullable ? d.unit : d.empty
        if (node.kind !== "lookahead") throw new LanguageLimit("Unsupported positional assertion " + node.kind + ".")
        const tested = alternatives(node.alternatives, d.all, mode)
        return d.meet(node.negate ? d.negative(tested) : tested, tail)
      }
      case "Backreference":
        throw new LanguageLimit("A captured backreference is outside the regular output language.")
      case "CapturingGroup":
        return alternatives(node.alternatives, tail, mode, insideRepeat)
      case "Group":
        return alternatives(node.alternatives, tail, withModifiers(mode, node), insideRepeat)
      case "Quantifier": {
        if (node.min > 4096 || (Number.isFinite(node.max) && node.max > 4096)) throw new LanguageLimit("The finite repetition bound exceeds the derivative budget.")
        const word = element(node.element, d.unit, mode, true)
        const suffix = node.max === Infinity ? [d.star(word)] : Array.from({ length: node.max - node.min }, () => d.union([word, d.unit]))
        return d.concat(...Array.from({ length: node.min }, () => word), ...suffix, tail)
      }
      case "Character":
      case "CharacterSet":
      case "CharacterClass":
        return d.concat(atom(node, mode), tail)
      case "ExpressionCharacterClass":
        throw new LanguageLimit("A set expression needs a Unicode string alphabet.")
    }
  }
  const sequence = (nodes: readonly AST.Element[], tail: Language, mode: Modes, insideRepeat: boolean): Language => {
    let pending = tail
    for (let i = nodes.length - 1; i >= 0; i--) pending = element(nodes[i]!, pending, mode, insideRepeat)
    return pending
  }

  return d.union(
    ast.alternatives.map((branch) => {
      const first = branch.elements[0]
      const anchor = first?.type === "Assertion" && first.kind === "start"
      const body = sequence(anchor ? branch.elements.slice(1) : branch.elements, d.all, flags, false)
      if (!anchor && !pattern.sticky) return d.concat(d.all, body)
      if (anchor && pattern.multiline && !pattern.sticky) {
        const newline = d.letter("newline", (c) => c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029")
        alphabet.literal("\n\r\u2028\u2029")
        return d.union([body, d.concat(d.all, newline, body)])
      }
      return body
    })
  )
}
