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

export const lowerPattern = (raw: string): string | undefined => {
  if (raw.length > 300) return undefined
  let text = raw.startsWith("^") ? raw.slice(1) : raw
  if (text.endsWith("$") && !text.endsWith("\\$")) text = text.slice(0, -1)
  let i = 0
  let errors = false
  const char = (): { readonly term: string; readonly unit?: string } => {
    const c = text[i++]
    if (c === "\\") {
      const escape = text[i++]
      if (escape === "d") return { term: DIGIT }
      if (escape === "w") return { term: `(re.union ${ALNUM} ${literal("_")})` }
      if (escape && /^[.()[\]{}+*?$^|\\/-]$/.test(escape)) return { term: literal(escape), unit: escape }
      errors = true
      return { term: literal("") }
    }
    if (c === undefined || !/^[ -~]$/.test(c)) errors = true
    return { term: literal(c ?? ""), ...(c !== undefined ? { unit: c } : {}) }
  }
  const atom = (): string => {
    const c = text[i]
    if (c === "[") {
      i += 1
      const negate = text[i] === "^"
      if (negate) i += 1
      const group: string[] = []
      while (i < text.length && text[i] !== "]") {
        const start = char()
        if (text[i] === "-" && text[i + 1] !== "]") {
          i += 1
          const end = char()
          if (start.unit && end.unit && start.unit <= end.unit) group.push(range(start.unit, end.unit))
          else errors = true
        } else group.push(start.term)
      }
      if (text[i++] !== "]" || group.length === 0) errors = true
      const terms = compose("re.union", group)
      return negate ? `(re.diff ${alphabet} ${terms})` : terms
    }
    if (c === "(") {
      i += 1
      if (text.slice(i, i + 2) === "?:") i += 2
      const sub = alternatives()
      if (text[i++] !== ")") errors = true
      return sub
    }
    if (c === ".") {
      i += 1
      return `(re.diff ${alphabet} ${chars("\r\n\u2028\u2029")})`
    }
    if (c === undefined || /[\^$*+?{}\]]/.test(c)) errors = true
    return char().term
  }
  const alternatives = (): string => {
    const parts: string[] = []
    while (true) {
      const sequence: string[] = []
      while (i < text.length && text[i] !== ")" && text[i] !== "|") {
        let a = atom()
        const quantifier = text[i]
        if (quantifier === "*" || quantifier === "+" || quantifier === "?") {
          a = `(re.${quantifier === "?" ? "opt" : quantifier} ${a})`
          i += 1
        } else if (quantifier === "{") {
          const m = /^\{(\d+)(?:,(\d+))?\}/.exec(text.slice(i))
          if (m && Number(m[2] ?? m[1]) <= 512 && Number(m[1]) <= Number(m[2] ?? m[1])) {
            a = `((_ re.loop ${Number(m[1])} ${Number(m[2] ?? m[1])}) ${a})`
            i += m[0].length
          } else errors = true
        }
        sequence.push(a)
      }
      parts.push(compose("re.++", sequence))
      if (text[i] !== "|") break
      i += 1
    }
    return compose("re.union", parts)
  }
  const regex = alternatives()
  return !errors && i === text.length ? regex : undefined
}
