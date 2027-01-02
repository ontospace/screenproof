import { RegExpParser, type AST } from "@eslint-community/regexpp"
import { jsString } from "./financial-model"

const literal = (c: string): string => `(str.to_re ${jsString(c)})`
const range = (a: string, b: string): string => `(re.range ${jsString(a)} ${jsString(b)})`
const compose = (op: string, args: readonly string[]): string => (args.length === 0 ? literal("") : args.length === 1 ? args[0]! : `(${op} ${args.join(" ")})`)
const alphabet = range("\u0000", "\uffff")
export const SCHEMA_STRING = `(re.* ${alphabet})`
export const INPUT_STRING = `(re.* (re.diff ${alphabet} (re.union ${literal("\n")} ${literal("\r")})))`
const LETTER = compose("re.union", [range("a", "z"), range("A", "Z")])
const DIGIT = range("0", "9")
const ALNUM = compose("re.union", [LETTER, DIGIT])
const chars = (s: string): string => compose("re.union", s.split("").map(literal))
const EMAIL_LOCAL = compose("re.union", [ALNUM, chars("_+-'")])
const EMAIL_LABEL = `(re.++ ${ALNUM} (re.* (re.union ${ALNUM} ${literal("-")})) ${literal(".")})`
// Supported conventional email contract: no leading, trailing or consecutive local dots and a letter-only TLD.
export const EMAIL = `(re.++ (re.+ ${EMAIL_LOCAL}) (re.* (re.++ ${literal(".")} (re.+ ${EMAIL_LOCAL}))) ${literal("@")} (re.+ ${EMAIL_LABEL}) ((_ re.loop 2 63) ${LETTER}))`

export type LoweredPattern = { readonly regex: string } | { readonly unsupported: string }
const MAX_REPETITION = 512
const WORD = `(re.union ${ALNUM} ${literal("_")})`
const without = (terms: string): string => `(re.diff ${alphabet} ${terms})`

class UnsupportedPattern extends Error {}
const reject = (construct: string): never => {
  throw new UnsupportedPattern(construct)
}

const unit = (node: AST.Character): string => (node.value > 0xffff ? reject(`astral character ${node.raw} in a character class`) : String.fromCharCode(node.value))

const lowerSet = (node: AST.CharacterSet): string => {
  if (node.kind === "any") return without(chars("\r\n\u2028\u2029"))
  if (node.kind !== "digit" && node.kind !== "word") return reject(`character set ${node.raw}`)
  const terms = node.kind === "digit" ? DIGIT : WORD
  return node.negate ? without(terms) : terms
}

const lowerClass = (node: AST.CharacterClass): string => {
  const members = node.elements.map((element): string => {
    if (element.type === "Character") return literal(unit(element))
    if (element.type === "CharacterClassRange") return range(unit(element.min), unit(element.max))
    if (element.type === "CharacterSet") return lowerSet(element)
    return element.type === "CharacterClass" ? lowerClass(element) : reject(`${element.type} ${element.raw}`)
  })
  const terms = members.length === 0 ? "re.none" : compose("re.union", members)
  return node.negate ? without(terms) : terms
}

const lowerQuantifier = (node: AST.Quantifier): string => {
  const { min, max } = node
  const element = lowerElement(node.element)
  if (max === Infinity && min <= 1) return `(re.${min === 0 ? "*" : "+"} ${element})`
  if (min === 0 && max === 1) return `(re.opt ${element})`
  if (min > MAX_REPETITION || (max !== Infinity && max > MAX_REPETITION)) return reject(`large quantifier ${node.raw}`)
  const loop = `((_ re.loop ${min} ${max === Infinity ? min : max}) ${element})`
  return max === Infinity ? `(re.++ ${loop} (re.* ${element}))` : loop
}

const lowerElement = (node: AST.Element): string => {
  switch (node.type) {
    case "Character":
      return literal(String.fromCodePoint(node.value))
    case "CharacterSet":
      return lowerSet(node)
    case "CharacterClass":
      return lowerClass(node)
    case "Group":
      return node.modifiers === null ? lowerAlternatives(node.alternatives, false) : reject(`group modifiers ${node.modifiers.raw}`)
    case "CapturingGroup":
      return lowerAlternatives(node.alternatives, false)
    case "Quantifier":
      return lowerQuantifier(node)
    default:
      return reject(`${node.type} ${node.raw}`)
  }
}

const isAnchor = (node: AST.Element | undefined, kind: "start" | "end"): boolean => node?.type === "Assertion" && node.kind === kind

// The browser already anchors the whole pattern, so an outer `^` or `$` adds nothing.
const lowerAlternatives = (alternatives: readonly AST.Alternative[], topLevel: boolean): string =>
  compose(
    "re.union",
    alternatives.map(({ elements }) => {
      const first = topLevel && isAnchor(elements[0], "start") ? 1 : 0
      const last = topLevel && elements.length > first && isAnchor(elements.at(-1), "end") ? -1 : undefined
      return compose("re.++", elements.slice(first, last).map(lowerElement))
    })
  )

const parser = new RegExpParser()

/** Lower an HTML `pattern` attribute. Browsers compile it with the `v` flag and ignore it when that fails. */
export const lowerPattern = (raw: string): LoweredPattern => {
  if (raw.length > 300) return { unsupported: "pattern longer than 300 characters" }
  let ast: AST.Pattern
  try {
    ast = parser.parsePattern(raw, 0, raw.length, { unicode: false, unicodeSets: true })
  } catch (error) {
    return { unsupported: error instanceof Error ? error.message : String(error) }
  }
  try {
    return { regex: lowerAlternatives(ast.alternatives, true) }
  } catch (error) {
    if (error instanceof UnsupportedPattern) return { unsupported: error.message }
    throw error
  }
}
